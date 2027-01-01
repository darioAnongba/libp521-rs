//! The fields for AVX2, which multiplies the low 32 bits of two words (chapter 10). An element has 2L signed limbs: word
//! j·CAPACITY + i has the limbs j and j + L of element i. c/avx2.c states the bounds on limbs.
use crate::fastp::machine::*;

/// Lays public points out one after the other. For secret ones four words hold a low limb of four entries, then a high
/// one.
pub fn table<const L: usize>(
    m: &Memory,
    x: Run,
    n: Run,
    t: &mut [u64],
    first: usize,
    secret: bool,
) {
    for i in 0..x.n {
        let at = first + i;
        for k in 0..2 * L {
            let w = m.0[FIELD_AT + k % L * CAPACITY + [x, n][k / L].at + i];
            if !secret {
                t[2 * L * at + k] = w;
                continue;
            }
            for h in 0..2 {
                let (word, shift) = (
                    &mut t[4 * (at / 4 * 2 * L + k) + 2 * h + at % 4 / 2],
                    at % 2 * 32,
                );
                *word = *word & !(0xffffffff << shift) | (w >> (32 * h) & 0xffffffff) << shift;
            }
        }
    }
}

pub fn pick<const L: usize>(m: &mut Memory, x: Run, n: Run, t: &[u64], size: usize, digit: usize) {
    for i in 0..x.n {
        let digit = m.digit(digit + i);
        let ((ex, en), sign) = (entry::<L>(t, size, digit), (digit & 1).wrapping_neg());
        for k in 0..L {
            m.0[FIELD_AT + k * CAPACITY + x.at + i] = ex[k];
            let y = en[k] ^ sign;
            m.0[FIELD_AT + k * CAPACITY + n.at + i] =
                y.wrapping_sub(sign) & 0xffffffff | (y >> 32).wrapping_sub(sign) << 32;
        }
    }
}
