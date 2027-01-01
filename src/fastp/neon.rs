//! Elements in asm/machine_aarch64.S are signed limbs: for NEON two in a word, for SVE2 one.
use crate::fastp::{machine::*, modulus::array, words::Entry};

pub struct Pairs;
pub struct Singles;

impl<const L: usize> Entry<L> for Pairs {
    fn negate(a: &[u64; L], mask: u64) -> [u64; L] {
        array(|i| {
            (a[i] ^ mask).wrapping_sub(mask) & 0xffffffff
                | ((a[i] >> 32) ^ mask).wrapping_sub(mask) << 32
        })
    }

    fn canonical(a: &[u64; L]) -> [u64; L] {
        *a
    }
}

impl<const L: usize> Entry<L> for Singles {
    fn negate(a: &[u64; L], mask: u64) -> [u64; L] {
        array(|i| (a[i] ^ mask).wrapping_sub(mask))
    }

    fn canonical(a: &[u64; L]) -> [u64; L] {
        *a
    }
}

/// Lays public entries out one after the other. Secret ones are all x, then all n, in groups of eight: half j of entry i
/// of a group is its half 8j + i.
pub fn table<const L: usize>(
    m: &Memory,
    x: Run,
    n: Run,
    t: &mut [u64],
    first: usize,
    size: usize,
    secret: bool,
) {
    for i in 0..2 * x.n {
        let (at, half, from) = (
            first + i / 2,
            i % 2 * L,
            FIELD_AT + L * ([x, n][i % 2].at + i / 2),
        );
        for j in 0..L {
            let (word, up) = (m.0[from + j], at % 2 * 32);
            if !secret {
                t[2 * L * at + half + j] = word;
                continue;
            }
            for k in 0..2 {
                let part = word >> (32 * k) & 0xffffffff;
                let to = &mut t[half * size + at / 8 * 8 * L + 8 * j + 4 * k + at % 8 / 2];
                *to = *to & 0xffffffff << (32 - up) | part << up;
            }
        }
    }
}
