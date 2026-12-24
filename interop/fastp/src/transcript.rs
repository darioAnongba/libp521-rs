use tiny_keccak::{Hasher, Shake};

include!("scalar_bytes.rs");

// Public data only. For x = q * 2^521 + r, q <= 127 and r < 2^521.
// x - q*n = r + q*(2^521 - n) < 2*n, so at most one more subtraction.
pub(super) fn reduce(mut x: [u8; 66]) -> [u8; 66] {
    let q = i32::from(x[0] >> 1);
    subtract(&mut x, q);
    if x >= ORDER {
        subtract(&mut x, 1);
    }
    x
}

// Keep the bytes sent to SHAKE observable without running the permutation
// in the model checker. The production sink forwards each slice directly.
pub(super) fn absorb<const N: usize>(tag: &[u8], parts: &[&[u8]], mut sink: impl FnMut(&[u8])) {
    fn frame(sink: &mut impl FnMut(&[u8]), data: &[u8]) {
        sink(&(data.len() as u64).to_be_bytes());
        sink(data);
    }
    frame(&mut sink, b"libp521/v4");
    frame(&mut sink, b"SHAKE256");
    frame(&mut sink, tag);
    sink(&(N as u64).to_be_bytes());
    for part in parts {
        frame(&mut sink, part);
    }
}

pub(super) fn expand<const N: usize>(tag: &[u8], parts: &[&[u8]]) -> [u8; N] {
    let mut out = [0; N];
    expand_into(tag, parts, &mut out);
    out
}

pub(super) fn expand_into<const N: usize>(tag: &[u8], parts: &[&[u8]], out: &mut [u8; N]) {
    let mut hash = Shake::v256();
    absorb::<N>(tag, parts, |bytes| hash.update(bytes));
    hash.finalize(out);
}

pub(super) fn secret_draw(tag: &[u8], parts: &[&[u8]]) -> fastp::Secret<66> {
    let mut x = fastp::Secret::zero();
    expand_into(tag, parts, &mut x.0);
    reduce_secret(&mut x.0);
    x
}

pub(super) fn challenge(r: &[u8], pk: &[u8], message: &[u8]) -> [u8; 66] {
    reduce(expand(b"schnorr/challenge", &[r, pk, message]))
}

pub(super) fn identifier(pk: &[u8; 66]) -> [u8; 32] {
    expand(b"hd/id", &[pk])
}

pub(super) fn normal(chain: &[u8; 64], pk: &[u8; 66], index: u32) -> ([u8; 66], [u8; 64]) {
    let block = expand::<130>(b"hd/normal", &[chain, pk, &index.to_be_bytes()]);
    (
        reduce(block[..66].try_into().unwrap()),
        block[66..].try_into().unwrap(),
    )
}

#[test]
fn scalar_boundaries() {
    let mut before = ORDER;
    before[65] -= 1;
    assert_eq!(reduce(before), before);
    assert_eq!(reduce(ORDER), [0; 66]);
    // Compare with a slower repeated subtraction over the entire range of high bits.
    for top in 0..=255 {
        let mut x = [255; 66];
        x[0] = top;
        let mut expected = x;
        while expected >= ORDER {
            subtract(&mut expected, 1);
        }
        assert_eq!(reduce(x), expected);
    }
}

// Form k*n and both neighbours by independent unsigned multiplication.
// The largest multiple that still fits in 66 bytes is 128*n.
#[test]
fn all_quotient_boundaries() {
    let mut one = [0; 66];
    one[65] = 1;
    let mut before = ORDER;
    before[65] -= 1;
    for k in 1..=128u16 {
        let mut x = [0u8; 66];
        let mut carry = 0u16;
        for i in (0..66).rev() {
            let word = k * u16::from(ORDER[i]) + carry;
            x[i] = word as u8;
            carry = word >> 8;
        }
        assert_eq!(carry, 0);
        assert_eq!(reduce(x), [0; 66]);
        let mut below = x;
        for b in below.iter_mut().rev() {
            let (next, borrow) = b.overflowing_sub(1);
            *b = next;
            if !borrow {
                break;
            }
        }
        assert_eq!(reduce(below), before);
        for b in x.iter_mut().rev() {
            let (next, overflow) = b.overflowing_add(1);
            *b = next;
            if !overflow {
                break;
            }
        }
        assert_eq!(reduce(x), one);
    }
}

pub(super) fn mask(bytes: &mut [u8; 66], secret: &[u8; 66]) {
    for (a, b) in bytes.iter_mut().zip(secret) {
        *a ^= b;
    }
}
