//! An element is a number modulo p = 2^521 − 1 in nine limbs at the bits 58i, so that 2^(58·9) = 2 (chapter 9).
//! An element of weight w has limbs of at most w·(2^58 + 2^14), the last half of that.
use crate::fastp::modulus::{Words, array};
use crate::fastp::words::{Element, Entry};

pub struct P521;

const MASK58: u64 = (1 << 58) - 1;

fn mask(i: usize) -> u64 {
    MASK58 >> (i / 8)
}

#[inline(always)]
fn dot<const K: usize>(x: [u64; K], y: [u64; K]) -> u128 {
    let mut sum = 0u128;
    for i in 0..K {
        sum = sum.wrapping_add(x[i] as u128 * y[i] as u128);
    }
    sum
}

/// Adds to c the product of a 3×3 Toeplitz matrix, with the diagonals d[0] (top right) to d[4], and the vector x.
#[inline(always)]
fn block(c: [u128; 3], d: &[u64], x: [u64; 3]) -> [u128; 3] {
    array(|i| c[i].wrapping_add(dot([d[2 + i], d[1 + i], d[i]], x)))
}

/// Writes the columns c, each below 17·7·24·2^116 < 2^128, as limbs.
#[inline(always)]
fn carry(mut c: [u128; 9]) -> [u64; 9] {
    for i in 0..8 {
        c[i + 1] += c[i] >> 58;
    }
    let mut z = array(|i| c[i] as u64 & mask(i));
    let over = (c[8] >> 57) + z[0] as u128; // what lies above bit 521 is below 2^71 and returns to limbs 0 and 1
    (z[0], z[1]) = (over as u64 & MASK58, z[1] + (over >> 58) as u64);
    z
}

/// Returns x + c, carried from limb to limb, and what lies above bit 521.
fn ripple(x: &[u64; 9], mut c: u64) -> ([u64; 9], u64) {
    let mut z = [0; 9];
    for i in 0..9 {
        let t = c.wrapping_add(x[i]); // as in the C; it does not wrap for weights up to 7
        c = t >> (58 - i / 8);
        z[i] = t & mask(i);
    }
    (z, c)
}

impl Element<9> for P521 {
    /// Returns a·b, of weight 1, for weights up to 7, in 54 word products (chapter 9).
    /// The matrix has the diagonals d(l) = a[l] for l ≥ 0 and 2·a[9+l] below; T(k) is its block around
    /// d(3k). The vector x is b plus 2p, written so that its thirds X0 ≥ X1 ≥ X2 step down limb by limb. Sums wrap modulo
    /// 2^128.
    #[inline(always)]
    fn mul(a: &[u64; 9], b: &[u64; 9]) -> [u64; 9] {
        const M: u64 = MASK58;
        const BIAS: [u64; 9] = [
            17 * M + 15,
            17 * M,
            17 * M,
            9 * M - 8,
            9 * M,
            9 * M,
            M - 8,
            M,
            M,
        ];
        let x: [u64; 9] = array(|i| b[i] + BIAS[i]);
        let third = |i: usize| array(|k| x[3 * i + k]);
        let less = |i: usize, j: usize| array(|k| x[3 * i + k] - x[3 * j + k]);
        let d: [u64; 17] = array(|i| if i < 8 { 2 * a[i + 1] } else { a[i - 8] }); // d(l) from l = −8 on
        let s: [u64; 11] = array(|i| d[i] + d[i + 3] + d[i + 6]);
        let p = block([0; 3], &d[3..], less(1, 2)); // T(−1)·(X1 − X2)
        let q = block([0; 3], &d[6..], less(0, 2)); // T(0)·(X0 − X2)
        let [c0, c1, c2] = block(array(|k| p[k].wrapping_add(q[k])), &s, third(2)); // (T(−2) + T(−1) + T(0))·X2
        let r = block([0; 3], &d[9..], less(0, 1)); // T(1)·(X0 − X1)
        let [c3, c4, c5] = block(array(|k| r[k].wrapping_sub(p[k])), &s[3..], third(1)); // (T(−1) + T(0) + T(1))·X1
        let [c6, c7, c8] = block(
            array(|k| r[k].wrapping_add(q[k]).wrapping_neg()),
            &s[6..],
            third(0),
        ); // (T(0) + T(1) + T(2))·X0
        carry([c0, c1, c2, c3, c4, c5, c6, c7, c8])
    }

    /// Returns a², in 45 word products.
    #[inline(always)]
    fn sqr(a: &[u64; 9]) -> [u64; 9] {
        let [a0, a1, a2, a3, a4, a5, a6, a7, a8] = *a;
        carry([
            dot([a0, a1, a2, a3, a4], [a0, 4 * a8, 4 * a7, 4 * a6, 4 * a5]),
            dot(
                [a0, a2, a3, a4, a5],
                [2 * a1, 4 * a8, 4 * a7, 4 * a6, 2 * a5],
            ),
            dot([a0, a1, a3, a4, a5], [2 * a2, a1, 4 * a8, 4 * a7, 4 * a6]),
            dot(
                [a0, a1, a4, a5, a6],
                [2 * a3, 2 * a2, 4 * a8, 4 * a7, 2 * a6],
            ),
            dot([a0, a1, a2, a5, a6], [2 * a4, 2 * a3, a2, 4 * a8, 4 * a7]),
            dot(
                [a0, a1, a2, a6, a7],
                [2 * a5, 2 * a4, 2 * a3, 4 * a8, 2 * a7],
            ),
            dot([a0, a1, a2, a3, a7], [2 * a6, 2 * a5, 2 * a4, a3, 4 * a8]),
            dot(
                [a0, a1, a2, a3, a8],
                [2 * a7, 2 * a6, 2 * a5, 2 * a4, 2 * a8],
            ),
            dot([a0, a1, a2, a3, a4], [2 * a8, 2 * a7, 2 * a6, 2 * a5, a4]),
        ])
    }

    /// The weights add up.
    #[inline(always)]
    fn add(x: &[u64; 9], y: &[u64; 9]) -> [u64; 9] {
        array(|i| x[i] + y[i])
    }

    /// Returns x + 8p − y, of weight 1, for weights up to 7.
    #[inline(always)]
    fn sub(x: &[u64; 9], y: &[u64; 9]) -> [u64; 9] {
        let t: [u64; 9] = array(|i| x[i] + 8 * mask(i) - y[i]);
        array(|i| (t[i] & mask(i)) + (t[(i + 8) % 9] >> (58 - (i == 0) as usize)))
    }

    fn set(w: &Words) -> [u64; 9] {
        array(|j| {
            (w[58 * j / 64] >> (58 * j % 64) | w[58 * j / 64 + 1] << 1 << (63 - 58 * j % 64))
                & MASK58
        })
    }

    #[inline] // the same
    fn get(x: &[u64; 9]) -> Words {
        let (x, mut w) = (Self::canonical(x), [0; 9]);
        for j in 0..9 {
            w[58 * j / 64] |= x[j] << (58 * j % 64);
            w[58 * j / 64 + 1] |= x[j] >> 1 >> (63 - 58 * j % 64);
        }
        w
    }
}

impl Entry<9> for P521 {
    /// Returns p − z if minus is all ones, for limbs within their widths.
    #[inline] // as from_bytes in modulus.rs
    fn negate(z: &[u64; 9], minus: u64) -> [u64; 9] {
        array(|i| z[i] ^ minus & mask(i))
    }

    /// Returns the limbs of the residue below p, for weights up to 7. A first pass leaves r < 2^521 and a carry c < 16,
    /// with x ≡ r + c. If r + c + 1 reaches 2^521, the residue is r + c − p, and else r + c.
    #[inline] // the same
    fn canonical(x: &[u64; 9]) -> [u64; 9] {
        let (r, c) = ripple(x, 0);
        ripple(&r, c + ripple(&r, c + 1).1).0
    }
}
