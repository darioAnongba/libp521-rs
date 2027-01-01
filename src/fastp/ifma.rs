//! The field for AVX-512 IFMA, which multiplies the low 52 bits of two words (chapter 10). Limb k of element i is word
//! k·CAPACITY + i. c/ifma.c states the bounds on limbs.
use crate::fastp::machine::*;

/// Lays public points out one after the other, and secret ones in groups of eight, limb by limb. An entry holds the limbs
/// as a product or a sum left them.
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
            t[if secret {
                (at / 8 * 2 * L + k) * 8 + at % 8
            } else {
                at * 2 * L + k
            }] = m.0[FIELD_AT + k % L * CAPACITY + [x, n][k / L].at + i];
        }
    }
}

/// The bias is the multiple of p from which SCAN subtracts, too (negation in gen/ifma.go): 3p on P-384, 2p on P-521.
pub fn pick<const L: usize>(m: &mut Memory, x: Run, n: Run, t: &[u64], size: usize, digit: usize) {
    const M47: u64 = 0xfffffffffffe;
    const M48: u64 = 0x1fffffffffffe;
    const M: u64 = 0x2fffffffffffd;
    let bias: &[u64] = match L {
        8 => &[
            0x20002fffffffd,
            0x1fffffffffffe,
            0x2fffcfffffffb,
            M,
            M,
            M,
            M,
            M,
        ],
        _ => &[M48, M48, M48, M48, M47, M47, M47, M47, M47, M47, M47],
    };
    for i in 0..x.n {
        let digit = m.digit(digit + i);
        let (e, sign) = (entry::<L>(t, size, digit), (digit & 1).wrapping_neg());
        for k in 0..L {
            m.0[FIELD_AT + k * CAPACITY + x.at + i] = e.0[k];
            m.0[FIELD_AT + k * CAPACITY + n.at + i] =
                (e.1[k] ^ sign).wrapping_add((bias[k] + 1) & sign);
        }
    }
}
