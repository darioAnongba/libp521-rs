use super::{Error, Result};
use p521::{FieldBytes, Scalar, elliptic_curve::ops::Reduce};
use sha3::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};
use zeroize::Zeroizing;

pub(super) fn expand<const N: usize>(tag: &str, parts: &[&[u8]]) -> [u8; N] {
    let mut h = Shake256::default();
    let frame = |h: &mut Shake256, data: &[u8]| {
        h.update(&(data.len() as u64).to_be_bytes());
        h.update(data);
    };
    frame(&mut h, b"libp521/v4");
    frame(&mut h, b"SHAKE256");
    frame(&mut h, tag.as_bytes());
    h.update(&(N as u64).to_be_bytes());
    for part in parts {
        frame(&mut h, part);
    }
    let mut out = [0; N];
    h.finalize_xof().read(&mut out);
    out
}

pub(super) fn scalar(bytes: &[u8; 66]) -> Result<Scalar> {
    let value = Scalar::from_bytes(&(*bytes).into());
    if !super::accepted(value.is_some()) {
        return Err(Error::Scalar);
    }
    Ok(value.unwrap_or(Scalar::ZERO))
}

// RustCrypto's Reduce subtracts at most once. Split off the first
// octet so both inputs are < n. Field multiplication handles the rest.
pub(super) fn reduce(bytes: &[u8; 66]) -> Scalar {
    let mut low = Zeroizing::new(*bytes);
    low[0] = 0;
    let mut radix = FieldBytes::default();
    radix[0] = 1;
    Scalar::from(u64::from(bytes[0])) * Scalar::reduce(&radix)
        + Scalar::reduce(&FieldBytes::from(*low))
}

pub(super) fn draw(tag: &str, parts: &[&[u8]]) -> Scalar {
    reduce(&Zeroizing::new(expand(tag, parts)))
}

#[test]
fn scalar_boundaries() {
    // Independent integer residues for the group order and largest possible draw.
    let mut order: [u8;66] = hex::decode("01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409").unwrap().try_into().unwrap();
    assert!(scalar(&order).is_err());
    assert_eq!(reduce(&order), Scalar::ZERO);
    order[65] -= 1;
    assert_eq!(scalar(&order).unwrap(), -Scalar::ONE);
    assert_eq!(
        hex::encode(reduce(&[0xff; 66]).to_bytes()),
        "000000000000000000000000000000000000000000000000000000000000000002d73cbc3e206834ca4019ff5b847b2d17e2251b23bb31dc28a2482470b763cdfb7f"
    );
}
