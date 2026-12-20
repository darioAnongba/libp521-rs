// Verify RustCrypto's scalar operators on arbitrary canonical Montgomery
// residues. The public conversion exposes limbs without a transmute.
use p521::{NistP521, Scalar, elliptic_curve::Curve};
use primefield::MontyFieldElement;

type Words = [u64; 9];

// The backend represents x as x·2^576 mod n. The harness never converts
// through field multiplication. See lean/Scalar.lean for the decoding law.
const N: Words = NistP521::ORDER.as_ref().to_words();

fn from_raw(w: Words) -> Scalar {
    Scalar::from(MontyFieldElement::from_montgomery_words(w))
}

fn raw(x: Scalar) -> Words {
    MontyFieldElement::from(x).to_montgomery_words()
}

fn canonical(w: &Words) -> bool {
    for i in (0..9).rev() {
        if w[i] != N[i] {
            return w[i] < N[i];
        }
    }
    false
}

fn any_residue() -> Words {
    let a: Words = kani::any();
    kani::assume(canonical(&a));
    a
}

// Independent base-2^64 integer addition, with room for a full carry.
// Inputs are at most n, so no valid sum can overflow the ninth limb.
fn sum(a: Words, b: Words) -> Words {
    let mut carry = 0;
    let mut result = [0; 9];
    for i in 0..9 {
        let total = u128::from(a[i]) + u128::from(b[i]) + carry;
        result[i] = total as u64;
        carry = total >> 64;
    }
    assert!(carry == 0);
    result
}

// Comparing words directly avoids a separate 72-byte memcmp unwind.
fn same(a: Words, b: Words) -> bool {
    let mut matches = true;
    for i in 0..9 {
        matches &= a[i] == b[i];
    }
    matches
}

// For canonical a,b,c the only choices are a+b=c or a+b=c+n.
fn check_sum(a: Words, b: Words, c: Words) {
    assert!(canonical(&c));
    let expected = sum(a, b);
    assert!(same(expected, c) | same(expected, sum(c, N)));
}

#[kani::proof]
fn addition() {
    let (a, b) = (any_residue(), any_residue());
    let c = raw(from_raw(a) + from_raw(b));
    kani::cover!(same(a, [0; 9]) && same(b, [0; 9]), "zero input reachable");
    kani::cover!(!same(c, sum(a, b)), "modular wrap reachable");
    check_sum(a, b, c);
}

#[kani::proof]
fn subtraction() {
    let (a, b) = (any_residue(), any_residue());
    let c = raw(from_raw(a) - from_raw(b));
    assert!(canonical(&c));
    // Uniqueness follows from the range check on c.
    check_sum(b, c, a);
}

#[kani::proof]
fn doubling() {
    let a = any_residue();
    check_sum(a, a, raw(from_raw(a).double()));
}

#[kani::proof]
fn negation() {
    let a = any_residue();
    let c = raw(-from_raw(a));
    assert!(canonical(&c));
    check_sum(a, c, [0; 9]);
}

// These check the exact input to Reduce. Wire.lean proves the integer
// range needed by one subtraction, independently of Montgomery conversion.
#[kani::proof]
#[kani::unwind(68)]
fn masked_draw() {
    let bytes: [u8; 66] = kani::any();
    let mut masked = bytes;
    crate::v6::protocol::transcript::mask_draw(&mut masked);
    assert_eq!(masked[0], bytes[0] % 2);
    assert_eq!(masked[1..], bytes[1..]);
}

#[kani::proof]
#[kani::unwind(68)]
fn challenge_embedding() {
    let bytes: [u8; 32] = kani::any();
    let padded = crate::v5::protocol::transcript::pad_challenge(bytes);
    for i in 0..66 {
        assert_eq!(padded[i], if i < 34 { 0 } else { bytes[i - 34] });
    }
}

// Both signing paths call the same byte routine. Quantify over all bytes,
// including masks whose first byte is outside the scalar encoding.
#[kani::proof]
#[kani::unwind(68)]
fn auxiliary_mask() {
    let secret: [u8; 66] = kani::any();
    let mask: [u8; 66] = kani::any();
    let mut out = secret;
    crate::v6::protocol::transcript::apply_aux_mask(&mut out, &mask);
    for i in 0..66 {
        assert_eq!(out[i], secret[i] ^ mask[i]);
    }
    kani::cover!(secret[0] < 2 && out[0] == 255);
    kani::cover!(out[65] != secret[65]);
}

// Check the locked recoder for *all* 66-byte inputs, even those beyond
// the group order. Only this harness replaces serialization. The actual
// PrimeFieldExt byte order and Radix16Decomposition code still run.
mod generator {
    use super::*;
    use primeorder::{PrimeField, Radix16Decomposition, Radix16Digits};

    thread_local! {
        static INPUT: std::cell::Cell<[u8; 66]> = const { std::cell::Cell::new([0; 66]) };
    }

    #[allow(dead_code, reason = "Called by Kani in place of to_repr")]
    fn representation(_: &Scalar) -> p521::FieldBytes {
        INPUT.get().into()
    }

    #[kani::proof]
    #[kani::stub(<Scalar as PrimeField>::to_repr, representation)]
    #[kani::unwind(135)]
    fn digits() {
        let bytes: [u8; 66] = kani::any();
        INPUT.set(bytes);
        let digits = Radix16Decomposition::<Radix16Digits<NistP521>>::new(&Scalar::ZERO);
        // Compare with Generator.accum in wider arithmetic, low byte first.
        let mut carry = 0i16;
        for i in 0..66 {
            let byte = i16::from(bytes[65 - i]);
            let low = byte % 16 + carry;
            let high = byte / 16 + (low + 8) / 16;
            carry = (high + 8) / 16;
            assert_eq!(i16::from(digits[2 * i]), low - 16 * ((low + 8) / 16));
            assert_eq!(i16::from(digits[2 * i + 1]), high - 16 * carry);
        }
        assert_eq!(i16::from(digits[132]), carry);
        kani::cover!(digits[0] == -8 && digits[1] == -8);
        // A final carry is reachable only because the input is unrestricted.
        kani::cover!(digits[132] == 1);
    }
}

// cmov uses native inline assembly on x86-64 and AArch64. These harnesses
// run separately with the dependency's portable cfg(miri) implementation.
// They check functional results only. No assembly or latency claim.
#[cfg(miri)]
mod portable {
    use super::*;

    // Check acceptance only. The returned value's Montgomery conversion
    // and the reduction of wide hash draws are separate obligations.
    #[kani::proof]
    #[kani::unwind(75)]
    fn external_scalar() {
        let bytes: [u8; 66] = kani::any();
        let mut words = [0; 9];
        for i in 0..66 {
            words[i / 8] |= u64::from(bytes[65 - i]) << (8 * (i % 8));
        }
        let result = crate::v4::protocol::transcript::scalar(&bytes);
        assert!(result.is_ok() == canonical(&words));
    }

    #[kani::proof]
    fn secret_scalar() {
        let a = any_residue();
        let result = crate::SigningKey::from_scalar(from_raw(a));
        assert!(result.is_ok() != same(a, [0; 9]));
        if let Ok(key) = result {
            assert!(same(raw(key.secret()), a));
        }
    }

    #[kani::proof]
    fn equality() {
        use p521::elliptic_curve::subtle::ConstantTimeEq;
        let (a, b) = (any_residue(), any_residue());
        assert!(bool::from(from_raw(a).ct_eq(&from_raw(b))) == same(a, b));
    }

    #[kani::proof]
    fn selection() {
        use p521::elliptic_curve::subtle::ConditionallySelectable;
        let (a, b) = (any_residue(), any_residue());
        let take_b: bool = kani::any();
        let selected =
            Scalar::conditional_select(&from_raw(a), &from_raw(b), (take_b as u8).into());
        assert!(same(raw(selected), if take_b { b } else { a }));
    }
}
