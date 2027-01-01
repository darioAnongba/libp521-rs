//! P-521 for MULX: limb j of an element is word 4·(j mod 3) + j/3 of twelve. c/p521.c has the bounds, p521.rs the tables.
use crate::fastp::{machine::*, modulus::array, p521::P521, words::Entry};

fn limb(element: usize, j: usize) -> usize {
    FIELD_AT + 12 * element + j % 3 * 4 + j / 3
}

pub fn table(m: &Memory, x: Run, n: Run, t: &mut [u64], first: usize, size: usize, secret: bool) {
    for i in 0..2 * x.n {
        let (at, half) = (first + i / 2, i % 2 * 9);
        let z = P521::canonical(&array(|j| m.0[limb([x, n][i % 2].at + i / 2, j)]));
        for j in 0..9 {
            t[if secret {
                half * size + at / 4 * 36 + 4 * j + at % 4
            } else {
                18 * at + half + j
            }] = z[j];
        }
    }
}

/// The tables of P-384. Of a secret limb of four entries the low halves come first, then the high ones.
pub fn table384(
    m: &Memory,
    x: Run,
    n: Run,
    t: &mut [u64],
    first: usize,
    size: usize,
    secret: bool,
) {
    for i in 0..12 * x.n {
        let (at, j) = (first + i / 12, i % 12);
        let w = m.0[FIELD_AT + 6 * ([x, n][j / 6].at + i / 12) + j % 6];
        if !secret {
            t[12 * at + j] = w;
            continue;
        }
        for h in 0..2 {
            let (word, shift) = (
                &mut t[j / 6 * 6 * size + at / 4 * 24 + j % 6 * 4 + 2 * h + at % 4 / 2],
                at % 2 * 32,
            );
            *word = *word & !(0xffffffff << shift) | (w >> (32 * h) & 0xffffffff) << shift;
        }
    }
}

pub fn pick(m: &mut Memory, x: Run, n: Run, t: &[u64], size: usize, digit: usize) {
    for i in 0..x.n {
        let digit = m.digit(digit + i);
        let e = entry::<9>(t, size, digit);
        let signed = P521::negate(e.1, (digit & 1).wrapping_neg());
        for j in 0..9 {
            m.0[limb(x.at + i, j)] = e.0[j];
            m.0[limb(n.at + i, j)] = signed[j];
        }
    }
}
