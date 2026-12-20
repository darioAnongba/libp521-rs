use p521::{
    ProjectivePoint as Point, Scalar,
    elliptic_curve::{
        Group,
        subtle::{ConditionallySelectable, ConstantTimeEq},
    },
};
use primefield::MontyFieldElement;
fn private<const N: usize>(mut value: [u8; N]) -> [u8; N] {
    ct_probe::secret(&mut value);
    value
}

// A clean Memcheck run is meaningless if the values being tested lost
// their marks. Require taint in each payload byte, ignoring the high
// octet where seven of the eight bits are fixed by the wire format.
fn check_scalar(bytes: &[u8; 66]) {
    assert!(ct_probe::marked(bytes)[1..].iter().all(|&v| v != 0));
}

fn check_signature<const N: usize>(bytes: &[u8; N]) {
    let marks = ct_probe::marked(bytes);
    // The compact header contains a public point and a private response bit.
    // All other point bits must be public. Every response tail byte must
    // retain taint through packing and the signer's self-check.
    let header = match N {
        131 => 2,
        132 => 0,
        _ => unreachable!(),
    };
    assert_eq!(marks[0], header);
    assert_eq!(marks[1..66], [0; 65]);
    assert!(marks[N - 65..].iter().all(|&v| v != 0));
}

// Kani uses the portable cmov backend for these operations. Here exercise
// the normal architecture-specific implementation with a marked predicate.
fn native_selection() {
    for byte in [1, 2] {
        let mut input = [0; 66];
        input[65] = byte;
        let x = Scalar::from_bytes(&private(input).into()).unwrap_or(Scalar::ZERO);
        let equal = x.ct_eq(&Scalar::ONE);
        let selected = Scalar::conditional_select(&Scalar::ZERO, &Scalar::ONE, equal);
        let out: [u8; 66] = selected.to_bytes().into();
        assert_ne!(ct_probe::marked(&[equal.unwrap_u8()]), [0]);
        assert_ne!(ct_probe::marked(&out)[65], 0);
        // Only the result of this synthetic predicate is public.
        assert_eq!(ct_probe::public(out[65]), u8::from(byte == 1));
    }
}

// Require the comparison to depend on the marked input. Reveal only its
// final bit, keeping both the stored residue and scalar bytes marked.
fn check_match<T: ConstantTimeEq + ?Sized>(actual: &T, expected: &T) {
    let same = actual.ct_eq(expected).unwrap_u8();
    assert_ne!(ct_probe::marked(&[same]), [0]);
    assert_eq!(ct_probe::public(same), 1);
}

fn raw(x: Scalar) -> [u64; 9] {
    MontyFieldElement::from(x).to_montgomery_words()
}

fn from_raw(words: [u64; 9]) -> Scalar {
    Scalar::from(MontyFieldElement::from_montgomery_words(words))
}

fn marked_word(mut words: [u64; 9], i: usize) -> Scalar {
    words[i] = u64::from_le_bytes(private(words[i].to_le_bytes()));
    from_raw(words)
}

fn montgomery_conversion() {
    let mut unit = [0; 9];
    unit[0] = 1;
    // The unscaled word 1 represents R⁻¹. Its import needs the final
    // subtraction, while the import of scalar 1 does not.
    for public in [Scalar::ZERO, Scalar::ONE, from_raw(unit), -Scalar::ONE] {
        let bytes: [u8; 66] = public.to_bytes().into();
        let words = raw(public);
        for i in 0..bytes.len() {
            let mut input = bytes;
            ct_probe::secret::<1>((&mut input[i..=i]).try_into().unwrap());
            let parsed = Scalar::from_bytes(&input.into());
            assert_eq!(ct_probe::public(parsed.is_some().unwrap_u8()), 1);
            check_match(&raw(parsed.unwrap_or(Scalar::ZERO))[..], &words[..]);
        }

        // Start export afresh, independently of the marked parser.
        for i in 0..words.len() {
            let out = marked_word(words, i).to_bytes();
            check_match(out.as_slice(), &bytes[..]);
        }
    }
}

// Use raw words so the inversion loop sees the desired low bits before
// any conversion. These cover the four cases in the convergence proof,
// including swaps around the 62-step batch boundary.
fn arithmetic_cases() -> impl Iterator<Item = Scalar> {
    let three = Scalar::ONE.double() + Scalar::ONE;
    let prefixes = [0, 1, 2, 3, 61, 62, 63, 519].map(|r| {
        let x = primefield::bigint::Uint::<9>::from_u64(3).shl_vartime(r);
        from_raw(x.to_words())
    });
    [Scalar::ZERO, Scalar::ONE, -Scalar::ONE, three, -three]
        .into_iter()
        .chain(prefixes)
}

fn montgomery_products() {
    let three = Scalar::ONE.double() + Scalar::ONE;
    // +1 and -1 exercise opposite final corrections when squared.
    for x in arithmetic_cases() {
        let triple = x.double() + x;
        let square = x * x;
        for i in 0..9 {
            let marked = marked_word(raw(x), i);
            check_match(&(marked * three), &triple);
            check_match(&(three * marked), &triple);
            check_match(&marked.square(), &square);
        }
    }
}

// Exercise the 9 × 1 and 9 + 1 word operations without a preceding
// scalar conversion. Only the final equality predicates are released.
fn wide_words() {
    use primefield::bigint::{Limb, Uint};
    type U = Uint<9>;
    type H = Uint<1>;

    // For R = 2^576, (R - 1)c has halves R - c and c - 1.
    for c in [1u64, (1 << 26) - 1, (1 << 62) - 1, 1 << 62] {
        let secret = u64::from_le_bytes(private(c.to_le_bytes()));
        let (lo, hi) = U::MAX.widening_mul(&H::from_u64(secret));
        let expected = U::ZERO.wrapping_sub(&U::from_u64(c));
        check_match(&lo.to_words()[..], &expected.to_words()[..]);
        check_match(&hi.to_words()[..], &[c - 1][..]);
    }

    // A borrow from word zero passes through the nine-word boundary.
    for low in [0u64, 1] {
        let secret = u64::from_le_bytes(private(low.to_le_bytes()));
        let (lo, borrow) = U::from_u64(secret).borrowing_sub(&U::ONE, Limb::ZERO);
        let (hi, borrow) = H::ZERO.borrowing_sub(&H::ZERO, borrow);
        let expected = low.wrapping_sub(1);
        check_match(&lo.to_words()[..], &[expected; 9][..]);
        check_match(&hi.to_words()[..], &[expected][..]);
        check_match(&borrow.0, &expected);
    }
}

fn montgomery_inverses() {
    for x in arithmetic_cases() {
        for i in 0..9 {
            let inverse = marked_word(raw(x), i).invert();
            let valid = inverse.is_some().unwrap_u8();
            // Branch only on the unmarked synthetic input. A rejected
            // inverse has no specified payload to compare.
            if x == Scalar::ZERO {
                assert_ne!(ct_probe::marked(&[valid]), [0]);
                assert_eq!(ct_probe::public(valid), 0);
            } else {
                assert_eq!(ct_probe::public(valid), 1);
                let y = inverse.unwrap_or(Scalar::ZERO);
                check_match(&(x * y), &Scalar::ONE);
            }
        }
    }
}

// Keep the fixed-base product private through comparison with a
// variable-base product computed from the unmarked synthetic input.
fn check_generator(mut bytes: [u8; 66], index: usize) {
    let expected = Point::GENERATOR * Scalar::from_bytes(&bytes.into()).unwrap();
    ct_probe::secret::<1>((&mut bytes[index..=index]).try_into().unwrap());
    let k = Scalar::from_bytes(&bytes.into()).unwrap_or(Scalar::ZERO);
    check_match(&Point::mul_by_generator(&k), &expected);
}

fn generator_windows() {
    // Exercise every signed low digit (-8 through 7) near both ends.
    // A high nibble of 7 carries exactly when the low digit is negative.
    for index in [65, 1] {
        for nibble in 0..16 {
            let mut bytes = [0; 66];
            bytes[index] = 0x70 | nibble;
            check_generator(bytes, index);
        }
    }
    // Propagate a carry all the way into the top byte.
    let mut chain = [0xff; 66];
    chain[0] = 0;
    chain[65] = 0x78;
    check_generator(chain, 65);
    for bit in [0, 1] {
        let mut top = [0; 66];
        top[0] = bit;
        check_generator(top, 0);
    }
}

macro_rules! exercise {
    ($draft:ident) => {
        mod $draft {
            use p521_bitcoin::$draft as draft;
            include!("exercise.rs");
        }
    };
}

exercise!(v4);
exercise!(v5);
exercise!(v6);

fn main() {
    if std::env::args().nth(1).as_deref() == Some("control") {
        if private([1])[0] != 0 {
            println!("control");
        }
        // Force a memory read using an undefined address bit. The array
        // spans every u8 index, so this cannot trip a bounds check.
        let table = std::hint::black_box([0u8; 256]);
        std::hint::black_box(table[usize::from(private([42])[0])]);
        return;
    }

    assert_eq!(ct_probe::marked(&private([0; 8])), [255; 8]);
    assert_eq!(ct_probe::marked(&ct_probe::public(private([1; 8]))), [0; 8]);
    native_selection();
    montgomery_conversion();
    montgomery_products();
    wide_words();
    montgomery_inverses();
    generator_windows();
    v4::run();
    v5::run();
    v6::run();
}
