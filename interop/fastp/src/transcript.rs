use tiny_keccak::{Hasher, Shake};

// SEC 2 section 2.6.1, big-endian group order.
const ORDER: [u8; 66] = [
    0x01, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xfa, 0x51, 0x86, 0x87, 0x83, 0xbf, 0x2f, 0x96, 0x6b, 0x7f, 0xcc, 0x01, 0x48, 0xf7, 0x09,
    0xa5, 0xd0, 0x3b, 0xb5, 0xc9, 0xb8, 0x89, 0x9c, 0x47, 0xae, 0xbb, 0x6f, 0xb7, 0x1e, 0x91, 0x38,
    0x64, 0x09,
];

fn subtract(x: &mut [u8; 66], multiple: i32) {
    let mut carry = 0;
    for (byte, order) in x.iter_mut().zip(ORDER).rev() {
        let value = i32::from(*byte) - multiple * i32::from(order) + carry;
        *byte = value as u8;
        carry = value >> 8;
    }
    debug_assert_eq!(carry, 0);
}

// Public data only. For x = q * 2^521 + r, q <= 127 and r < 2^521.
// x - q*n = r + q*(2^521 - n) < 2*n, so at most one more subtraction.
fn reduce(mut x: [u8; 66]) -> [u8; 66] {
    let q = i32::from(x[0] >> 1);
    subtract(&mut x, q);
    if x >= ORDER {
        subtract(&mut x, 1);
    }
    x
}

fn frame(hash: &mut Shake, data: &[u8]) {
    hash.update(&(data.len() as u64).to_be_bytes());
    hash.update(data);
}

pub(super) fn challenge(r: &[u8], pk: &[u8], message: &[u8]) -> [u8; 66] {
    let mut hash = Shake::v256();
    frame(&mut hash, b"libp521/v4");
    frame(&mut hash, b"SHAKE256");
    frame(&mut hash, b"schnorr/challenge");
    hash.update(&66u64.to_be_bytes());
    for part in [r, pk, message] {
        frame(&mut hash, part);
    }
    let mut out = [0; 66];
    hash.finalize(&mut out);
    reduce(out)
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
