//! Connect the 64-bit Kani harness to the independent Lean representation.
#![cfg(target_pointer_width = "64")]

use p521::{NistP521, Scalar, elliptic_curve::Curve};
use p521_bitcoin::{Error, SigningKey};
use primefield::MontyFieldElement;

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
        assert_eq!(MontyFieldElement::from(x).to_montgomery_words(), expected);
        let from_words = Scalar::from(MontyFieldElement::from_montgomery_words(expected));
        assert_eq!(from_words.to_bytes(), x.to_bytes());
    }
}

#[test]
fn wrapped_zero_is_not_a_key() {
    let last = Scalar::from(MontyFieldElement::from_montgomery_words(vector("last")));
    let wrapped = last + Scalar::ONE;
    assert_eq!(wrapped, Scalar::ZERO);
    assert_eq!(wrapped - Scalar::ONE, last);
    assert_eq!(last.double(), last - Scalar::ONE);
    assert!(matches!(
        SigningKey::from_bytes(&wrapped.to_bytes().into()),
        Err(Error::Scalar)
    ));
}
