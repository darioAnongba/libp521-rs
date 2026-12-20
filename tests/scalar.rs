//! Connect the 64-bit Kani harness to the independent Lean representation.
#![cfg(target_pointer_width = "64")]

use p521::{NistP521, Scalar, elliptic_curve::Curve};
use p521_bitcoin::{Error, SigningKey};
use primefield::{MontyFieldElement, bigint::Uint};

fn vector(name: &str) -> [u64; 9] {
    let values = include_str!("vectors/scalar.txt")
        .lines()
        .find_map(|row| {
            let (key, values) = row.split_once(' ')?;
            (key == name).then_some(values)
        })
        .unwrap();
    let mut values = values.split_whitespace();
    let words = std::array::from_fn(|_| values.next().unwrap().parse().unwrap());
    assert!(values.next().is_none());
    words
}

fn raw(x: Scalar) -> [u64; 9] {
    MontyFieldElement::from(x).to_montgomery_words()
}

fn from_raw(words: [u64; 9]) -> Scalar {
    Scalar::from(MontyFieldElement::from_montgomery_words(words))
}

fn be_bytes(x: &Uint<9>) -> [u8; 66] {
    std::array::from_fn(|i| {
        let j = 65 - i;
        (x.as_words()[j / 8] >> (8 * (j % 8))) as u8
    })
}

#[test]
fn montgomery_boundaries() {
    assert_eq!(NistP521::ORDER.as_ref().to_words(), vector("order"));
    let mut top = [0; 66];
    top[0] = 1;
    let high = Scalar::from_bytes(&top.into()).unwrap();
    for (name, x) in [
        ("one", Scalar::ONE),
        ("last", -Scalar::ONE),
        ("bit520", high),
    ] {
        let expected = vector(name);
        assert_eq!(raw(x), expected);
        let from_words = from_raw(expected);
        assert_eq!(from_words.to_bytes(), x.to_bytes());
    }
}

#[test]
fn wrapped_zero_is_not_a_key() {
    let last = from_raw(vector("last"));
    let wrapped = last + Scalar::ONE;
    assert_eq!(wrapped, Scalar::ZERO);
    assert_eq!(wrapped - Scalar::ONE, last);
    assert_eq!(last.double(), last - Scalar::ONE);
    assert!(matches!(
        SigningKey::from_bytes(&wrapped.to_bytes().into()),
        Err(Error::Scalar)
    ));
}

// Read the parameters attached to p521::Scalar, even though P-521's
// concrete parameter type is private to the dependency.
#[test]
fn conversion_parameters() {
    use primefield::{MontyFieldParams, bigint::modular::FixedMontyParams};
    fn params<M: MontyFieldParams<9>>(_: MontyFieldElement<M, 9>) -> FixedMontyParams<9> {
        M::PARAMS
    }

    let p = params(MontyFieldElement::from(Scalar::ONE));
    assert_eq!(p.modulus().as_ref().to_words(), vector("order"));
    assert_eq!(p.one().to_words(), vector("one"));
    assert_eq!(p.r2().to_words(), vector("r2"));
    assert_eq!(p.mod_neg_inv().0, vector("negInv")[0]);
    assert_eq!(p.mod_inv().to_words(), [vector("negInv")[0].wrapping_neg()]);
}

#[test]
fn conversion_in_both_directions() {
    // Independent of Montgomery multiplication. Starting at R and R⁻¹
    // from Lean, double modulo n for each power of two and both signs.
    let n = NistP521::ORDER;
    let mut encoded = Uint::from_words(vector("one"));
    let mut decoded = Uint::from_words(vector("inverse"));
    for bit in 0..521 {
        let mut power = [0; 9];
        power[bit / 64] = 1 << (bit % 64);
        let x = Uint::from_words(power);
        for (plain, mont, retrieved) in [
            (x, encoded, decoded),
            (
                n.as_ref().wrapping_sub(&x),
                n.as_ref().wrapping_sub(&encoded),
                n.as_ref().wrapping_sub(&decoded),
            ),
        ] {
            let bytes = be_bytes(&plain);
            let parsed = Scalar::from_bytes(&bytes.into()).unwrap();
            assert_eq!(raw(parsed), mont.to_words(), "import at bit {bit}");
            assert_eq!(from_raw(mont.to_words()).to_bytes().as_slice(), bytes);
            assert_eq!(
                from_raw(plain.to_words()).to_canonical(),
                retrieved,
                "export at bit {bit}"
            );
        }
        encoded = encoded.double_mod(n.as_nz_ref());
        decoded = decoded.double_mod(n.as_nz_ref());
    }
}

#[test]
fn conversion_correction_and_rejection() {
    // Lean's correction_cases shows the uncorrected import of R⁻¹ is
    // n + 1. The importer must store the single word 1, never n + 1.
    let inverse = Uint::from_words(vector("inverse"));
    let raw_one = Uint::<9>::ONE.to_words();
    assert_eq!(raw(Scalar::from_uint(&inverse).unwrap()), raw_one);
    assert_eq!(from_raw(raw_one).to_canonical(), inverse);
    let n = *NistP521::ORDER.as_ref();
    for bad in [n, n.wrapping_add(&Uint::ONE)] {
        assert!(bool::from(Scalar::from_uint(&bad).is_none()));
        let bytes = be_bytes(&bad);
        assert!(bool::from(Scalar::from_bytes(&bytes.into()).is_none()));
        assert!(matches!(SigningKey::from_bytes(&bytes), Err(Error::Scalar)));
    }
}

// Independent of Montgomery reduction. Work directly on residues using a
// full 1152-bit product and integer division by the group order.
fn wide_mod(x: Uint<9>, y: Uint<9>) -> Uint<9> {
    Uint::rem_wide(x.widening_mul(&y), NistP521::ORDER.as_nz_ref())
}

fn residues() -> impl Iterator<Item = Uint<9>> {
    let n = *NistP521::ORDER.as_ref();
    let boundaries =
        ["one", "last", "bit520", "inverse", "r2"].map(|s| Uint::from_words(vector(s)));
    let bits = (0..521).flat_map(move |i| {
        let mut words = [0; 9];
        words[i / 64] = 1 << (i % 64);
        let power = Uint::from_words(words);
        [power, n.wrapping_sub(&power)]
    });
    boundaries.into_iter().chain(bits)
}

#[test]
fn products_and_squares() {
    let inverse = Uint::from_words(vector("inverse"));
    let mut y = Uint::from_words(vector("r2"));
    for x in residues().chain([Uint::ZERO]) {
        let a = from_raw(x.to_words());
        let b = from_raw(y.to_words());
        let product = wide_mod(wide_mod(x, y), inverse).to_words();
        let square = wide_mod(wide_mod(x, x), inverse).to_words();
        assert_eq!(raw(a * b), product);
        assert_eq!(raw(b * a), product);
        assert_eq!(raw(a.square()), square);
        assert_eq!(raw(a * a), square);
        y = y.double_mod(NistP521::ORDER.as_nz_ref());
    }
}

#[test]
fn square_correction() {
    // Lean's square_correction_cases checks both sides of the correction.
    for sign in ["one", "last"] {
        let x = from_raw(vector(sign));
        assert_eq!(raw(x.square()), vector("one"));
        assert_eq!(raw(x * -x), vector("last"));
    }
    // The uncorrected square of -1 would be noncanonical on the wire.
    let unreduced = NistP521::ORDER
        .as_ref()
        .wrapping_add(&Uint::from_words(vector("one")));
    assert!(matches!(
        SigningKey::from_bytes(&be_bytes(&unreduced)),
        Err(Error::Scalar)
    ));
}

#[test]
fn inverses_match_lean() {
    assert!(bool::from(Scalar::ZERO.invert().is_none()));
    for name in ["one", "last", "bit520", "r2", "inverse"] {
        let x = from_raw(vector(name));
        assert_eq!(raw(x.invert().unwrap()), vector(&format!("inv_{name}")));
    }
}

#[test]
fn inverses_are_canonical_and_adjusted() {
    let r2 = Uint::from_words(vector("r2"));
    let n = NistP521::ORDER.as_nz_ref();
    // Raw multiples of three force r initial even steps. Cover the
    // polygon cases and swaps on either side of batch boundaries.
    let prefixes = [0, 1, 2, 3, 25, 26, 27, 61, 62, 63, 123, 124, 125, 519]
        .map(|r| Uint::<9>::from_u64(3).shl_vartime(r));
    for x in residues().chain(prefixes) {
        let inverse = from_raw(x.to_words()).invert().unwrap();
        let y = Uint::from_words(raw(inverse));
        assert!(y < *n.as_ref());
        assert_eq!(wide_mod(x, y), r2);
        assert_ne!(wide_mod(x, y.add_mod(&Uint::ONE, n)), r2);
    }
}

// Negating a nonzero residue changes the required sign of its inverse.
// Exercise the borrow across each of the eight internal word boundaries.
#[test]
fn inverse_sign_at_word_boundaries() {
    let n = NistP521::ORDER.as_nz_ref();
    let r2 = Uint::from_words(vector("r2"));
    for i in 1..=8 {
        let bit = Uint::<9>::ONE.shl_vartime(64 * i);
        for x in [
            bit.wrapping_sub(&Uint::ONE),
            bit,
            bit.wrapping_add(&Uint::ONE),
        ] {
            let a = from_raw(x.to_words());
            let y = a.invert().unwrap();
            let opposite = (-a).invert().unwrap();
            assert_eq!(opposite, -y);
            assert_eq!(wide_mod(x, Uint::from_words(raw(y))), r2);
            assert_ne!(wide_mod(x, Uint::from_words(raw(opposite))), r2);
            assert_eq!(raw(-a), n.as_ref().wrapping_sub(&x).to_words());
        }
    }
}
