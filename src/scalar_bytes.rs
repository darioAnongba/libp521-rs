//! Canonical scalar byte checks and constant-time reduction modulo the
//! secp521r1 group order `n`.

/// Big-endian group order `n` of secp521r1 (SEC 2, section 2.6.1).
pub(crate) const ORDER: [u8; 66] = [
    0x01, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xfa, 0x51, 0x86, 0x87, 0x83, 0xbf, 0x2f, 0x96, 0x6b, 0x7f, 0xcc, 0x01, 0x48, 0xf7, 0x09,
    0xa5, 0xd0, 0x3b, 0xb5, 0xc9, 0xb8, 0x89, 0x9c, 0x47, 0xae, 0xbb, 0x6f, 0xb7, 0x1e, 0x91, 0x38,
    0x64, 0x09,
];

fn subtract_digit(input: u8, modulus: u8, multiple: i32, carry: i32) -> (u8, i32) {
    let value = i32::from(input) - multiple * i32::from(modulus) + carry;
    (value as u8, value >> 8)
}

#[cfg(any(feature = "musig2", feature = "hd"))]
fn subtract_order(x: &mut [u8; 66], multiple: i32) {
    let mut carry = 0;
    for (byte, order) in x.iter_mut().zip(ORDER).rev() {
        (*byte, carry) = subtract_digit(*byte, order, multiple, carry);
    }
    debug_assert_eq!(carry, 0);
}

/// Constant-time reduction of a 66-byte big-endian secret scalar modulo `n`.
#[cfg(any(feature = "musig2", feature = "hd"))]
pub(crate) fn reduce_secret(x: &mut [u8; 66]) {
    subtract_order(x, i32::from(x[0] >> 1));
    let mut diff = crate::fastp::Secret::<66>::zero();
    let mut borrow = 0;
    for i in (0..66).rev() {
        (diff.0[i], borrow) = subtract_digit(x[i], ORDER[i], 1, borrow);
    }
    let keep = core::hint::black_box(borrow as u8);
    for (byte, &other) in x.iter_mut().zip(diff.0.iter()) {
        *byte = (*byte & keep) | (other & !keep);
    }
}

/// Return `true` iff `x < n` (zero is allowed). Constant-time in `x`.
pub(crate) fn canonical_scalar(x: &[u8; 66]) -> bool {
    let mut borrow = 0i32;
    let mut i = 66usize;
    while i > 0 {
        i -= 1;
        borrow = subtract_digit(x[i], ORDER[i], 1, borrow).1;
    }
    borrow == -1
}

/// Return `true` iff `0 < x < n`. Constant-time in `x`.
pub(crate) fn valid_secret(x: &[u8; 66]) -> bool {
    let mut any = 0u8;
    let mut i = 0usize;
    while i < 66 {
        any |= x[i];
        i += 1;
    }
    let nonzero = u8::from(any != 0);
    let below_n = u8::from(canonical_scalar(x));
    (core::hint::black_box(nonzero) & core::hint::black_box(below_n)) != 0
}

/// Return `true` iff `x < p = 2^521 - 1`.
pub(crate) fn canonical_field(x: &[u8; 66]) -> bool {
    if x[0] > 1 {
        return false;
    }
    if x[0] == 0 {
        return true;
    }
    // x[0] == 1: valid iff not all trailing 65 bytes are 0xff.
    let mut i = 1usize;
    while i < 66 {
        if x[i] != 0xff {
            return true;
        }
        i += 1;
    }
    false
}
