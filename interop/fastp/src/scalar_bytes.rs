// SEC 2 section 2.6.1, big-endian group order.
pub(super) const ORDER: [u8; 66] = [
    0x01, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xfa, 0x51, 0x86, 0x87, 0x83, 0xbf, 0x2f, 0x96, 0x6b, 0x7f, 0xcc, 0x01, 0x48, 0xf7, 0x09,
    0xa5, 0xd0, 0x3b, 0xb5, 0xc9, 0xb8, 0x89, 0x9c, 0x47, 0xae, 0xbb, 0x6f, 0xb7, 0x1e, 0x91, 0x38,
    0x64, 0x09,
];

pub(super) fn subtract_digit(input: u8, order: u8, multiple: i32, carry: i32) -> (u8, i32) {
    let value = i32::from(input) - multiple * i32::from(order) + carry;
    (value as u8, value >> 8)
}

pub(super) fn subtract(x: &mut [u8; 66], multiple: i32) {
    let mut carry = 0;
    for (byte, order) in x.iter_mut().zip(ORDER).rev() {
        (*byte, carry) = subtract_digit(*byte, order, multiple, carry);
    }
    debug_assert_eq!(carry, 0);
}

// Same bound as reduce. Always compute the second subtraction and select
// with the final borrow. Do not compare secret byte slices lexicographically.
pub(super) fn reduce_secret(x: &mut [u8; 66]) {
    subtract(x, i32::from(x[0] >> 1));
    let mut diff = fastp::Secret::<66>::zero();
    finish_secret(x, &mut diff.0);
}

pub(super) fn finish_secret(x: &mut [u8; 66], diff: &mut [u8; 66]) {
    let mut borrow = 0;
    for i in (0..66).rev() {
        (diff[i], borrow) = subtract_digit(x[i], ORDER[i], 1, borrow);
    }
    let keep = core::hint::black_box(borrow as u8);
    for (byte, &other) in x.iter_mut().zip(diff.iter()) {
        *byte = (*byte & keep) | (other & !keep);
    }
}

// Received responses can be zero. Imported keys cannot.
pub(super) fn canonical(x: &[u8; 66]) -> bool {
    let mut borrow = 0;
    for i in (0..66).rev() {
        borrow = subtract_digit(x[i], ORDER[i], 1, borrow).1;
    }
    borrow == -1
}

pub(super) fn valid_secret(x: &[u8; 66]) -> bool {
    let any = x.iter().fold(0, |v, b| v | b);
    (any != 0) & canonical(x)
}
