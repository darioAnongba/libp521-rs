//! Numbers of nine words, and arithmetic modulo p or n. All runs in constant time unless it says otherwise.
use crate::fastp::arch::{adc, opaque, sbb};
use crate::fastp::machine::SLOT;

pub type Words = [u64; 9];

/// Returns [f(0), f(1), …].
#[inline(always)]
pub fn array<T: Copy + Default, const N: usize>(f: impl Fn(usize) -> T) -> [T; N] {
    let mut z = [T::default(); N];
    for i in 0..N {
        z[i] = f(i);
    }
    z
}

pub fn number(w: &[u64], at: usize) -> Words {
    let w = &w[at..at + 9];
    array(|i| w[i])
}

#[inline(always)]
pub fn put(w: &mut [u64], at: usize, x: &[u64]) {
    w[at..][..x.len()].copy_from_slice(x)
}

/// Reads up to eight bytes, big-endian, as from_bytes reads up to 72.
pub fn word(b: &[u8]) -> u64 {
    let mut w = 0;
    for i in 0..b.len() {
        w = w << 8 | b[i] as u64;
    }
    w
}

#[inline] // a copy for each caller, called directly (see run384 in words.rs)
pub fn from_bytes(b: &[u8]) -> Words {
    let mut w = [0; 9]; // whole words: a part of one could pass for an address
    for i in 0..b.len().div_ceil(8) {
        let end = b.len() - 8 * i;
        w[i] = word(&b[end.saturating_sub(8)..end]);
    }
    w
}

/// Returns the low word of x·y + a + c, and leaves the high word in c.
fn mul_add(x: u64, y: u64, a: u64, c: &mut u64) -> u64 {
    let t = x as u128 * y as u128 + a as u128 + *c as u128;
    *c = (t >> 64) as u64;
    t as u64
}

/// Adds the first N words, with the carry c.
#[inline(always)]
pub fn adds<const N: usize>(x: &[u64], y: &[u64], c: &mut u64) -> [u64; N] {
    let mut z = [0; N];
    for i in 0..N {
        z[i] = adc(x[i], y[i], c);
    }
    z
}

#[inline(always)]
pub fn subs<const N: usize>(x: &[u64], y: &[u64], c: &mut u64) -> [u64; N] {
    let mut z = [0; N];
    for i in 0..N {
        z[i] = sbb(x[i], y[i], c);
    }
    z
}

pub fn add(x: &Words, y: &Words) -> Words {
    adds(x, y, &mut 0)
}

/// Also returns the borrow: 1 if x < y.
pub fn sub(x: &Words, y: &Words) -> (Words, u64) {
    let mut c = 0;
    (subs(x, y, &mut c), c)
}

/// Is zero if all words of x are veil.
pub fn differs(x: &[u64], veil: u64) -> u64 {
    let mut or = 0;
    for i in 0..x.len() {
        or |= x[i] ^ veil;
    }
    or
}

/// Returns 1 if 0 < x < m and 0 if not.
pub fn in_range(x: &Words, m: &Words) -> u64 {
    let or = differs(x, 0);
    sub(x, m).1 & (or | or.wrapping_neg()) >> 63
}

pub fn reduce(x: &Words, m: &Words) -> Words {
    let (t, borrow) = sub(x, m);
    let keep = opaque(borrow.wrapping_neg());
    array(|i| t[i] ^ (t[i] ^ x[i]) & keep) // x modulo m if x < 2m
}

#[inline(never)] // for code that other crates compile, so that reduce is not exported (see run384 in words.rs)
pub fn plus(x: &Words, y: &Words, m: &Words) -> Words {
    reduce(&add(x, y), m)
}

#[inline(never)] // the same for mul
pub fn product(x: &Words, y: &Words, m: &[u64], size: usize) -> Words {
    mul(x, y, m, size)
}

// A modulus has four slots: m, with −1/m modulo 2^64 in word 9; m, −m and 64·scale modulo m in limbs.
const LIMBS: usize = SLOT;
const NEGATED: usize = 2 * SLOT;
const START: usize = 3 * SLOT;

/// Montgomery's multiplication: returns x·y/2^(64·size) modulo m, for x, y < m < 2^(64·size) and m < 2^575.
pub fn mul(x: &Words, y: &Words, m: &[u64], size: usize) -> Words {
    let mut t = [0; 10];
    for i in 0..size {
        let (mut c, mut over) = (0, 0);
        for j in 0..size {
            t[j] = mul_add(x[j], y[i], t[j], &mut c);
        }
        let high = adc(t[size], c, &mut over);
        let q = t[0].wrapping_mul(m[9]);
        c = 0;
        mul_add(m[0], q, t[0], &mut c);
        for j in 1..size {
            t[j - 1] = mul_add(m[j], q, t[j], &mut c);
        }
        let mut carry = 0;
        t[size - 1] = adc(high, c, &mut carry);
        t[size] = over + carry;
    }
    reduce(&number(&t, 0), &number(m, 0)) // t < 2m < 2^576
}

// Limbs are a signed number in radix 2^60: all in use but the last lie in [0, 2^60).
const MASK60: u64 = (1 << 60) - 1;

fn limbs(w: &Words) -> Words {
    array(|i| {
        (w[60 * i / 64] >> (60 * i % 64) | w[60 * i / 64 + 1] << 1 << (63 - 60 * i % 64)) & MASK60
    })
}

/// A matrix [u, v, q, r] of k steps has 2^k·f' = u·f + v·g and 2^k·g' = q·f + r·g, with |u| + |v| ≤ 2^k and
/// |q| + |r| ≤ 2^k. Signed words are held unsigned.
type Matrix = [u64; 4];

fn sar(x: u64, k: u32) -> u64 {
    (x as i64 >> k) as u64
}

fn dot(a: u64, x: u64, b: u64, y: u64) -> u64 {
    a.wrapping_mul(x).wrapping_add(b.wrapping_mul(y))
}

fn smul(x: u64, y: u64) -> i128 {
    (x as i64 as i128).wrapping_mul(y as i64 as i128)
}

/// Runs 30 half-delta steps, which depend on the low 30 bits of f and g, from the counter t = −1 − c. A marker added to
/// g comes out as the column (v, r); the column (u, q) follows by a division modulo 2^32 (chapter 7,
/// the twelve-operation step).
fn divsteps(f: u64, g: u64, t: &mut u64) -> Matrix {
    let (f, g) = (f & ((1 << 30) - 1), g & ((1 << 30) - 1));
    let mut inv = (3 * f) ^ 2; // 1/f modulo 2^5, then 2^10, 2^20 and 2^40
    for _ in 0..3 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(f.wrapping_mul(inv)));
    }
    let (mut x, mut y) = (f >> 1, g + (1 << 61)); // x = (f − 1)/2
    for _ in 0..30 {
        let (neg, odd) = (opaque(sar(*t, 63)), opaque((y & 1).wrapping_neg()));
        let swap = neg & odd;
        y = sar(y, 1).wrapping_sub((x ^ neg) & odd);
        x = x.wrapping_sub(y & swap);
        *t = (*t ^ swap).wrapping_sub(1);
    }
    let (v, r) = (
        sar(x.wrapping_add(1 << 29), 30),
        sar(y.wrapping_add(1 << 30), 31),
    );
    let column = |z: u64, v: u64| {
        sar(
            (z << 30).wrapping_sub(v.wrapping_mul(g)).wrapping_mul(inv) << 32,
            32,
        )
    };
    [column((x << 1) + 1, v), v, column(y, r), r]
}

/// Sets a = (u·a + v·b + j·m)/2^60 and b = (q·a + r·b + k·m)/2^60 for a matrix of 60 steps, with the j and k in [0,
/// 2^60) that make the divisions exact if MODULO. If not, they are 0, and the divisions have to be exact as they stand.
/// The limbs of a and b are stored with the bits of veil flipped.
#[inline(always)]
fn update<const MODULO: bool>(
    a: &mut Words,
    b: &mut Words,
    [u, v, q, r]: Matrix,
    m: &[u64],
    count: usize,
    veil: u64,
) {
    let (a0, b0) = (a[0] ^ veil, b[0] ^ veil);
    let (j, k) = (
        dot(u, a0, v, b0).wrapping_mul(m[9]) & MASK60,
        dot(q, a0, r, b0).wrapping_mul(m[9]) & MASK60,
    );
    let (mut ac, mut bc) = (0, 0);
    for i in 0..count {
        let (ai, bi) = (a[i] ^ veil, b[i] ^ veil);
        let mut x = smul(u, ai)
            .wrapping_add(smul(v, bi))
            .wrapping_add(smul(ac, 1));
        let mut y = smul(q, ai)
            .wrapping_add(smul(r, bi))
            .wrapping_add(smul(bc, 1));
        if MODULO {
            (x, y) = (
                x.wrapping_add(smul(j, m[LIMBS + i])),
                y.wrapping_add(smul(k, m[LIMBS + i])),
            );
        }
        if i > 0 {
            (a[i - 1], b[i - 1]) = (x as u64 & MASK60 ^ veil, y as u64 & MASK60 ^ veil);
        }
        (ac, bc) = ((x >> 60) as u64, (y >> 60) as u64);
    }
    (a[count - 1], b[count - 1]) = (ac ^ veil, bc ^ veil);
}

/// Returns scale/x modulo m for x < m prime to m, or 0 if x is 0, by divsteps (chapter 7). f and d are held negated. If x is
/// public, it stops as soon as it can. count limbs hold 32m and a sign. Limbs are often small, so they are stored under
/// an alternating-bit mask, the veil, and pass for no address (see digit in machine.h).
pub fn inverse(x: &Words, m: &[u64], count: usize, passes: usize, public: bool) -> Words {
    let veil = opaque(0x5555_5555_5555_5555);
    let veiled = |x: Words| array(|i| x[i] ^ veil);
    // f·start ≡ d·x, g·start ≡ e·x
    let (mut f, mut g, mut d, mut e) = (
        veiled(number(m, NEGATED)),
        veiled(limbs(x)),
        [veil; 9],
        veiled(number(m, START)),
    );
    let mut t = u64::MAX;
    for _ in 0..passes {
        let (f0, g0) = (f[0] ^ veil, g[0] ^ veil);
        let a = divsteps(f0, g0, &mut t);
        let b = divsteps(
            dot(a[0], f0, a[1], g0) >> 30,
            dot(a[2], f0, a[3], g0) >> 30,
            &mut t,
        );
        let c = array(|i| dot(b[i & 2], a[i & 1], b[i | 1], a[i & 1 | 2]));
        update::<false>(&mut f, &mut g, c, m, count, veil);
        update::<true>(&mut d, &mut e, c, m, count, veil);
        if public && differs(&g[..count], veil) == 0 {
            break;
        }
    }
    // Now f = ±1, or d = 0, and |d| < (passes + 1)·m ≤ 32m. So (f·d + 32m)/64 modulo m comes out in [0, 2m).
    update::<true>(
        &mut d,
        &mut veiled(number(m, LIMBS)),
        [1u64.wrapping_sub((f[0] ^ veil) & 2) << 54, 1 << 59, 0, 0],
        m,
        count,
        veil,
    );
    let mut z = [0; 9];
    for i in 0..9 {
        z[60 * i / 64] |= (d[i] ^ veil) << (60 * i % 64);
        z[60 * i / 64 + 1] |= (d[i] ^ veil) >> 1 >> (63 - 60 * i % 64);
    }
    reduce(&z, &number(m, 0))
}

pub fn power_of_two(k: usize, m: &Words) -> Words {
    let mut z = [1, 0, 0, 0, 0, 0, 0, 0, 0];
    for _ in 0..k {
        z = reduce(&add(&z, &z), m);
    }
    z
}

/// Fills the four slots of the odd number m, for the scale 2^scale.
pub fn new_modulus(slots: &mut [u64], m: Words, scale: usize, count: usize) {
    let mut inv = m[0];
    for _ in 0..5 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(m[0].wrapping_mul(inv)));
    }
    let mut negated = limbs(&m);
    update::<false>(
        &mut negated,
        &mut [0; 9],
        [(1u64 << 60).wrapping_neg(), 0, 0, 0],
        slots,
        count,
        0,
    );
    let all = [m, limbs(&m), negated, limbs(&power_of_two(scale + 6, &m))];
    for i in 0..4 {
        put(slots, SLOT * i, &all[i]);
    }
    slots[9] = inv.wrapping_neg();
}
