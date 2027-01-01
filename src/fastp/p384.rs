//! An element is a residue below p = 2^384 − δ, δ = 2^128 + 2^96 − 2^32 + 1, in six words (chapter 9).
use crate::fastp::arch::{adc, opaque, sbb};
use crate::fastp::modulus::{Words, adds, array, subs};
use crate::fastp::words::{Element, Entry};

pub struct P384;

/// Returns the words t, plus p if mask is all ones, modulo 2^384.
#[inline(always)]
fn add_p(t: &[u64], mask: u64) -> [u64; 6] {
    let m = opaque(mask);
    adds(t, &[m >> 32, m << 32, m << 1, m, m, m], &mut 0)
}

/// Adds h·δ + bias·2^192 to the six words t[0] to t[5], for h = (t[6], t[7], t[8], h3) with a small h3, and returns the
/// carry. With y = 2^64 and e = 2^32·h, h·δ = h + y²·h + (y − 1)·e (chapter 9).
#[inline(always)]
fn fold(t: &mut [u64], h3: u64, bias: u64) -> u64 {
    let (h0, h1, h2, mut c) = (t[6], t[7], t[8], 0);
    let s: [u64; 5] = adds(t, &[h0, h1, h2, h1, h2], &mut c); // h, and the top of y²·h
    let top = h3 + c;
    let e = [
        h0 << 32,
        h1 << 32 | h0 >> 32,
        h2 << 32 | h1 >> 32,
        h3 << 32 | h2 >> 32,
        0,
    ];
    c = 0;
    t[0] = sbb(s[0], e[0], &mut c); // (y − 1)·e, from word 1 on in f
    let mut f: [u64; 4] = subs(&e, &e[1..], &mut c);
    c = 0;
    f[1] = adc(f[1], h0, &mut c); // the rest of y²·h and of h
    f[2] = adc(f[2], h3 + bias, &mut c);
    f[3] = f[3].wrapping_add(c);
    c = 0;
    for i in 0..4 {
        t[1 + i] = adc(s[1 + i], f[i], &mut c);
    }
    t[5] = adc(t[5], top, &mut c);
    c
}

/// Returns the twelve words t modulo p. The first fold adds 2^384, which the second turns into δ. So the last carry says
/// whether the folded value v < 2p is p or more: the six words hold v + δ modulo 2^384, which is then v − p.
#[inline(always)]
fn reduce(mut t: [u64; 12]) -> [u64; 6] {
    let c = fold(&mut t[3..], 0, 1);
    let c = fold(&mut t, c, 0);
    add_p(&t, c.wrapping_sub(1))
}

/// Sums the products x[j]·y[i], or those with j > i if upper.
#[inline(always)]
fn rows(x: &[u64; 6], y: &[u64; 6], upper: bool) -> [u64; 12] {
    let mut t = [0; 12];
    for i in 0..6 {
        let mut c = 0;
        for j in if upper { i + 1 } else { 0 }..6 {
            let p = x[j] as u128 * y[i] as u128 + t[i + j] as u128 + c as u128;
            (t[i + j], c) = (p as u64, (p >> 64) as u64);
        }
        t[i + 6] = c;
    }
    t
}

impl Element<6> for P384 {
    #[inline(always)]
    fn mul(x: &[u64; 6], y: &[u64; 6]) -> [u64; 6] {
        reduce(rows(x, y, false))
    }

    #[inline(always)]
    fn sqr(x: &[u64; 6]) -> [u64; 6] {
        let (t, mut c) = (rows(x, x, true), 0);
        let t: [u64; 12] = adds(&t, &t, &mut c);
        let d: [u64; 12] =
            array(|i| ((x[i / 2] as u128 * x[i / 2] as u128) >> (64 * (i % 2))) as u64);
        reduce(adds(&t, &d, &mut c))
    }

    #[inline(always)]
    fn add(x: &[u64; 6], y: &[u64; 6]) -> [u64; 6] {
        const P: [u64; 6] = [0xffffffff, 0xffffffff00000000, !1, !0, !0, !0];
        let (mut c, mut top) = (0, 0);
        let t: [u64; 6] = adds(x, y, &mut top);
        let t: [u64; 6] = subs(&t, &P, &mut c);
        add_p(&t, top.wrapping_sub(c))
    }

    #[inline(always)]
    fn sub(x: &[u64; 6], y: &[u64; 6]) -> [u64; 6] {
        let mut c = 0;
        let t: [u64; 6] = subs(x, y, &mut c);
        add_p(&t, c.wrapping_neg())
    }

    fn set(w: &Words) -> [u64; 6] {
        array(|i| w[i])
    }

    fn get(x: &[u64; 6]) -> Words {
        array(|i| if i < 6 { x[i] } else { 0 })
    }
}

impl Entry<6> for P384 {
    /// Returns −z if mask is all ones.
    #[inline] // as from_bytes in modulus.rs
    fn negate(z: &[u64; 6], mask: u64) -> [u64; 6] {
        Self::sub(&array(|i| z[i] & !mask), &array(|i| z[i] & mask))
    }

    #[inline] // the same
    fn canonical(x: &[u64; 6]) -> [u64; 6] {
        *x
    }
}
