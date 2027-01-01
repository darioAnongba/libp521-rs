//! The operations.
use crate::fastp::arch::drain;
use crate::fastp::comb::*;
use crate::fastp::field::{Field, Kind};
use crate::fastp::layouts::layout;
use crate::fastp::machine::*;
use crate::fastp::modulus::*;
use crate::fastp::system::{Cpu, Secret, prefetch, to_line, wipe};
use crate::fastp::{chains::CHAINS, windows::*};

const PARAMETERS: [[Words; 5]; 2] = [
    // p, n, b, and x and y of G
    [
        hex(b"fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff"),
        hex(b"ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973"),
        hex(b"b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef"),
        hex(b"aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7"),
        hex(b"3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f"),
    ],
    [
        hex(b"1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"),
        hex(b"1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409"),
        hex(b"051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00"),
        hex(b"0c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66"),
        hex(b"11839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650"),
    ],
];

/// Columns and tables for PUBLIC, SECRET and ONCE, by curve, and then for fields with lanes, which want eight columns.
/// c/curve.c says why the additions cannot fail for them.
#[rustfmt::skip]
const SHAPES: [[[[usize; 2]; 3]; 2]; 2] = [
    [[[6, 8], [4, 16], [64, 1]],  // P-384
     [[8, 6], [8, 8], [64, 1]]],  // with lanes
    [[[8, 8], [6, 16], [87, 1]],  // P-521
     [[8, 8], [8, 11], [87, 1]]], // with lanes
];

// The programs. c/curve.c lists what they read and leave.
numbers!(usize, 0; PUBLIC_KEY ECDH ECDH_PREPARED SIGN SCALARS PREPARED PREPARED_SUM ONCE_BOTH ONCE_BOTH_SUM ONCE_KEY ONCE_G ONCE_G_SUM COMPARE ON_CURVE ONCE_COMB ROUTINE_SUM POINT_CHECK TIMES_KEY KEY_BY ECDH_BY SIGN_BY PROGRAMS);
numbers!(usize, 0; JAC HOM); // forms, as in c/routines.h
/// Returns the byte of CHOICE that names the routine, which is also the n of the END behind BASE or TIMES.
fn byte_of(code: Code) -> usize {
    (code - BASE) as usize + 2
}

/// Moves a bit of cpu to its place in PACE.
fn given(cpu: u64, from: u32, to: u32) -> u64 {
    (cpu >> from & 1) << to
}

/// Adds it to a pace that may have it.
fn also(pace: u64, cpu: u64, from: u32, to: u32) -> u64 {
    pace & !(1 << to) | ((pace >> to | cpu >> from) & 1) << to
}
const IFMA_AT: u32 = Cpu::IFMA.trailing_zeros();
const AVX2_AT: u32 = Cpu::AVX2.trailing_zeros();
const SHORT_AT: u32 = Cpu::SHORT.trailing_zeros();
const MIXED_AT: u32 = Cpu::MIXED.trailing_zeros();
const TO_PACED: u32 = PACED.trailing_zeros();
const TO_WIDE: u32 = WIDE.trailing_zeros();
const TO_PAIRED: u32 = PAIRED.trailing_zeros();
const TO_WIDE_PAIR: u32 = WIDE_PAIR.trailing_zeros();
const TO_RUNS: u32 = RUNS.trailing_zeros();

const POINT: usize = DIGITS_AT / SLOT; // routines need no digits, and find their point there
const OPEN_BYTE: usize = 6; // the byte of CHOICE for Open384
const OPEN_WORDS: usize = 13; // its program, which stands before ROUTINE_SUM
const BARE_POINT: usize = 4; // in place of a shape: no comb, the point goes to POINT
const ONCE_WORDS: usize = 32 * 22; // the table of a point seen once, in the largest layout

#[cfg(not(fastp_method))]
const METHOD: usize = 0;
#[cfg(fastp_method)] // make check-methods
const METHOD: usize = hex(env!("FASTP_METHOD").as_bytes())[0] as usize;

/// A method for Curve::with: sums begin at 2P, and take a double-and-add for each column.
pub const COMB_START: usize = 0x100;
/// Eight columns, from the top one: an offset on P-384, spare places on P-521.
pub const COMB_EIGHT: usize = 0x200;
/// The same with four or ten columns.
pub const COMB_TOP: usize = 0x300;
/// Doubling as two sums, on sums of many tables.
pub const COMB_SUMS: usize = 0x400;
/// Doubling as two sums, on four tables.
pub const COMB_FOURS: usize = 0x500;

/// An input was refused, or a signature is not valid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Error;

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        f.write_str("input refused or signature not valid")
    }
}

impl core::error::Error for Error {}

macro_rules! pair {
    ($doc:literal, $name:ident) => {
        #[doc = $doc]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $name<const L: usize>(pub [[u8; L]; 2]);

        impl<const L: usize> TryFrom<&[u8]> for $name<L> {
            type Error = Error;
            fn try_from(b: &[u8]) -> Result<Self, Error> {
                check(b.len() == 2 * L)?;
                Ok($name([
                    b[..L].try_into().unwrap(),
                    b[L..].try_into().unwrap(),
                ]))
            }
        }

        impl<const L: usize> AsRef<[u8]> for $name<L> {
            fn as_ref(&self) -> &[u8] {
                self.0.as_flattened()
            }
        }
    };
}
pair!(
    "x and y, as in SEC 1 without the first byte. The calls check that it lies on the curve.",
    Point
);
pair!(
    "r and s, not in DER. Both s and n − s are valid.",
    Signature
);

impl<const L: usize> Point<L> {
    fn words(&self) -> [Words; 2] {
        [from_bytes(&self.0[0]), from_bytes(&self.0[1])]
    }
}

/// Words for a curve (320 KiB). Like the next two, it has seven to spare for a start on a cache line.
pub const CURVE_WORDS: usize = 40880 + 7;
/// Words for a key (220 KiB).
pub const KEY_WORDS: usize = 28192 + 7;
/// Words for a peer (81 KiB).
pub const PEER_WORDS: usize = SEED_AT + 4 + 7;
const SEED_AT: usize = 10368;

/// The memory of a call, 70 KiB. It holds no key or nonce afterwards; what ecdh and multiply made from the seed may stay.
pub struct Work {
    p: Program,
    once: [u64; ONCE_WORDS],
}

impl Work {
    const ZERO: Work = {
        let field = Field {
            kind: Kind::P384,
            unit: 0,
            entry: 0,
            least: 0,
            last: 0,
            bits: 0,
            limbs: 0,
            passes: 0,
            set: 0,
        };
        Work {
            p: Program {
                m: Memory([0; MEMORY]),
                op: [0; PIECE],
                field,
                live: false,
                length: 0,
                top: 0,
            },
            once: [0; ONCE_WORDS],
        }
    };
    /// For a static, a thread-local or a Box: it is large for a stack.
    #[inline]
    pub const fn new() -> Work {
        Work::ZERO
    }
}

impl Default for Work {
    #[inline]
    fn default() -> Work {
        Work::new()
    }
}

/// A curve with integers of L bytes. Make it once; it is only read after that.
pub struct Curve<'a, const L: usize> {
    c: Parameters,
    programs: &'a [u64],
    start: [usize; PROGRAMS + 1], // of each program, then the end
    made: usize,                  // the element at which the comb of a point seen once is made
    windows: [usize; 2], // for another method: where its tables are made, in programs and in elements
    public: &'a [u64],   // the combs of G
    secret: &'a [u64],
}
/// P-384.
pub type P384<'a> = Curve<'a, 48>;
/// P-521.
pub type P521<'a> = Curve<'a, 66>;

/// Per-key tables, for a key that verifies many signatures. A curve whose Cpu picks another field (machine and layout)
/// refuses them.
pub struct Key<const L: usize, T>(Comb<T>, Point<L>);
/// Stored peer tables, for a peer that comes back. The words give away the seed, and are cleared on drop. Give it a slice
/// or a Vec: an array would be moved, and leave copies.
pub struct Peer<const L: usize, T: AsMut<[u64]>>(Comb<T>);
/// Random bytes, fresh for each call and independent of the key. Results do not depend on them. They blind the point, so
/// that the peer cannot aim words in memory at the prefetcher of Apple's M2.
pub type Seed = Secret<32>;

impl<const L: usize, T: AsMut<[u64]>> Drop for Peer<L, T> {
    fn drop(&mut self) {
        wipe(self.0.words.as_mut())
    }
}

/// Tables from word start of the caller's words on, and the field and method that laid them out.
struct Comb<T> {
    words: T,
    start: usize,
    field: Kind,
    method: usize,
}

/// Returns the first word on a cache line, if there are enough.
fn aligned(words: &[u64], enough: usize) -> Result<usize, Error> {
    check(words.len() >= enough)?;
    Ok(to_line(words))
}

const fn hex(s: &[u8]) -> Words {
    let (mut w, mut i) = ([0; 9], 0);
    while i < s.len() {
        let x = s[s.len() - 1 - i];
        w[i / 16] |= ((x & 15) as u64 + (x >> 6) as u64 * 9) << (i % 16 * 4);
        i += 1;
    }
    w
}

fn shift_right(w: Words, k: usize) -> Words {
    let mut z = array(|i| w[i] >> k);
    for i in 0..8 {
        z[i] |= w[i + 1] << (64 - k);
    }
    z
}

/// Sets T2 to 2^256 plus the seed, given by its words. Over a factor that the peer cannot foresee, it cannot give the
/// form of an address to a word that the key selects: Apple's M2 would load from it, whatever DIT says. It can still
/// make an x-coordinate zero.
fn factor(m: &mut Memory, seed: impl Fn(usize) -> u64) {
    m.set_slot(T2, [0, 0, 0, 0, 1, 0, 0, 0, 0]);
    four_words(&mut m.0[SLOT * T2..], seed);
}

/// Writes the words of a seed where they stay.
fn four_words(w: &mut [u64], seed: impl Fn(usize) -> u64) {
    for i in 0..4 {
        w[i] = seed(i);
    }
}

/// Returns word i, from the lowest, of the seed as a number.
fn seed_word(seed: &[u8; 32], i: usize) -> u64 {
    word(&seed[24 - 8 * i..32 - 8 * i])
}

/// Returns 2^k.
fn power(k: usize) -> Words {
    let mut w = [0; 9];
    w[k / 64] = 1 << (k % 64);
    w
}

fn is_zero(x: &Words) -> bool {
    differs(x, 0) == 0
}

fn check(ok: bool) -> Result<(), Error> {
    if ok { Ok(()) } else { Err(Error) }
}

impl Program {
    fn word_op(&mut self, code: Code, n: usize, d: usize, a: usize, b: usize) {
        self.emit(code, n, SLOT * d, SLOT * a, SLOT * b)
    }

    fn wmul(&mut self, d: usize, a: usize) {
        self.word_op(WMUL, self.field.bits.div_ceil(64), d, a, N)
    }

    /// Opens a program.
    fn begin(&mut self) {
        self.top = FIRST;
        self.set(NOUGHT, ZERO);
        self.set(UNITY, ONE);
    }

    /// Reads a number in [1, n − 1].
    fn scalar(&mut self, slot: usize, input: usize) {
        self.emit(LOAD, self.field.bits.div_ceil(8), SLOT * slot, input, 0);
        self.word_op(CHECK, 0, 0, slot, N);
    }

    /// Writes T0, and T1 behind it if both, and ends a program on secrets with END end.
    fn store(&mut self, both: bool, end: usize) {
        let size = self.field.bits.div_ceil(8);
        self.emit(STORE, size, 0, SLOT * T0, 0);
        if both {
            self.emit(STORE, size, size, SLOT * T1, 0);
        }
        self.emit(END, end, 0, 0, 0);
    }

    /// Sets T0, and T1 if both, to the coordinates of [2k]P, for the comb of P and the secret in slot k, and clears its
    /// elements. If blind, the comb is a kept one over the factor in T2.
    fn multiple(&mut self, s: &Shape, k: usize, blind: bool, both: bool, nonce: bool) {
        self.sum(s, [k; 2], RESULT, both, s, false);
        self.coordinates(k, blind, both, nonce);
    }

    fn coordinates(&mut self, k: usize, blind: bool, both: bool, nonce: bool) {
        let z = RESULT.slice(2, 4);
        if blind {
            self.factor();
            self.mul(z, z, SCALE);
        }
        // Elements 8 to top are cleared here, where the stores overlap the inversion; the last line clears those below.
        // Units with lanes may have written three elements more. A count has 8 bits, hence runs of 248.
        let end = (self.top + 6) & !3;
        for j in 0..(end - 8).div_ceil(248) {
            let i = 8 + 248 * j;
            self.mov(run(i, (end - i).min(248)), NOUGHT);
        }
        if both {
            self.add(z, z, z); // over (2F², 2F³), affine finds the same 1/F, and y for N = 2y·F³
            self.affine(RESULT.elem(0), RESULT.elem(1), z, false);
            self.get(T1, RESULT.elem(1));
        } else {
            self.get(T3, z.elem(0));
            self.word_op(CHECK, 0, 0, T3, P);
            self.invert(T3, T3, P, false);
            if nonce {
                self.invert(k, k, N, false); // next to the other, so that a machine can do both at once
            }
            self.set(z.elem(0), T3);
            self.mul(RESULT.elem(0), RESULT.elem(0), z.elem(0));
        }
        self.get(T0, RESULT.elem(0));
        self.mov(run(1, 8), NOUGHT);
    }

    /// Runs a routine on the scalar in slot k. Leaves the coordinates below p from WORK on, the first also in r, and
    /// returns their form.
    fn by_routine(&mut self, code: Code, k: usize, r: Run) -> usize {
        self.word_op(code, byte_of(code), WORK, k, POINT);
        let order = [0, 2, 1]; // at no constant stride, which the prefetcher of Granite Rapids would follow
        for j in 0..3 {
            self.word_op(REDUCE, 0, WORK + order[j], WORK + order[j], P);
        }
        for j in 0..3 {
            if order[j] < r.n {
                self.set(r.elem(order[j]), WORK + order[j]);
            }
        }
        if code == BASE && self.field.divides() {
            HOM
        } else {
            JAC
        }
    }

    /// Asks for the code of a division; the other routines do that themselves.
    fn ask(&mut self, code: Code) {
        if self.field.divides() {
            self.emit(ASK, 1 + (code == PAIR) as usize, 0, 0, 0);
        }
    }

    /// As whole, where a division gives x. If k is a nonce, T1 gets R/k.
    fn divided(&mut self, code: Code, k: usize, division: Code) {
        let z = RESULT.elem(0);
        self.ask(division);
        let form = self.by_routine(code, k, RESULT.slice(0, 0));
        self.word_op(CHECK, 0, 0, WORK + 2, P);
        if form == JAC {
            self.set(z, WORK + 2);
            self.sqr(z, z);
            self.get(WORK + 2, z);
        }
        self.mov(run(1, if code == TIMES { 15 } else { 8 }), NOUGHT); // with what scale_point has left
        if division == PAIR {
            self.wmul(k, HALF); // k/2, as INVERT gives R/2x
            self.word_op(WADD, 0, WORK + 1, k, ZERO);
        }
        self.word_op(division, 1, T0, WORK + 2, WORK);
    }

    /// Fails unless the point in POINT is on the curve; T3 holds 4b.
    fn on_curve(&mut self) {
        let (xn, squares) = (RESULT.slice(0, 2), RESULT.slice(2, 4));
        let (x, n, t, off, b, three) = (
            xn.elem(0),
            xn.elem(1),
            squares.elem(0),
            squares.elem(1),
            SECOND.elem(0),
            SECOND.elem(1),
        );
        self.set(x, POINT);
        self.set(n, POINT + 1);
        self.set(b, T3);
        self.add(n, n, n);
        self.add(three, UNITY, UNITY);
        self.add(three, three, UNITY);
        self.sqr(squares, xn);
        self.add(x, x, x);
        self.sub(t, t, three);
        self.sub(off, off, b);
        self.mul(t, t, x);
        self.sub(off, off, t);
        self.sub(off, off, t); // (2y)² − 4b − 4·(x³ − 3x)
        self.get(T3, off);
        self.word_op(WADD, 0, T3, T3, ONE);
        self.word_op(WADD, 0, T1, ONE, ONE);
        self.word_op(CHECK, 0, 0, T3, T1);
    }

    /// As multiple, by a routine, for [k]P itself.
    fn whole(&mut self, code: Code, k: usize, both: bool) {
        if !both && self.field.divides() {
            return self.divided(code, k, DIVIDE);
        }
        let (r, z) = (RESULT.slice(0, 1 + both as usize), RESULT.slice(2, 4));
        self.ask(DIVIDE); // whose code is that of INVERT
        let form = self.by_routine(code, k, r);
        self.word_op(CHECK, 0, 0, WORK + 2, P);
        self.invert(T3, WORK + 2, P, false);
        self.set(z.elem(1), T3);
        if form == JAC {
            self.sqr(z.elem(0), z.elem(1));
            if both {
                self.mul(z.elem(1), z.elem(1), z.elem(0));
            }
            self.mul(r, r, z.slice(0, r.n));
        } else {
            self.mul(r, r, z.elem(1));
        }
        if both {
            self.get(T1, r.elem(1));
        }
        self.get(T0, r.elem(0));
        self.mov(run(1, if code == TIMES { 15 } else { 8 }), NOUGHT);
    }

    /// Brings the point over the factor in T2.
    fn scale_point(&mut self) {
        let r = RESULT.slice(0, 2);
        self.factor();
        for i in 0..2 {
            self.set(r.elem(i), POINT + i);
        }
        self.mul(r, r, SCALE);
        for i in 0..2 {
            self.get(POINT + i, r.elem(i));
        }
        self.word_op(WADD, 0, POINT + 2, T2, ZERO);
    }

    /// Turns the coordinates in r into (X, N, F², F³).
    fn projective(&mut self, form: usize, r: Run) {
        let z = run(FIRST, 1);
        self.add(r.elem(1), r.elem(1), r.elem(1));
        self.mov(z, r.elem(2));
        self.sqr(r.elem(2), z);
        self.mul(r.elem(3), r.elem(2), z);
        if form == HOM {
            self.mul(r.elem(0), r.elem(0), z);
            self.mul(r.elem(1), r.elem(1), r.elem(2));
        }
    }

    /// Adds SECOND to RESULT. Leaves F² in T3; if that is zero, T2 is zero for equal points.
    fn join_points(&mut self) {
        let raised = run(FIRST, 2); // both points are brought over the product of their F
        self.mul(raised, SECOND.slice(0, 2), RESULT.slice(2, 4));
        self.mul(RESULT.slice(0, 2), RESULT.slice(0, 2), SECOND.slice(2, 4));
        self.mul(RESULT.slice(2, 4), RESULT.slice(2, 4), SECOND.slice(2, 4));
        self.get(T3, RESULT.elem(2));
        self.word_op(CHECK, 0, 0, T3, P);
        self.sub(SECOND.elem(0), raised.elem(1), RESULT.elem(1));
        self.get(T2, SECOND.elem(0));
        let pair = [
            RESULT.elem(0),
            RESULT.elem(1),
            raised.elem(0),
            raised.elem(1),
        ];
        self.level(Frame(FIRST + 4), pair, [RESULT.elem(2), RESULT.elem(3)], 1);
        self.get(T3, RESULT.elem(2));
    }

    fn routine_sum(&mut self, words: &mut [u64], mut start: usize) -> usize {
        if self.field.routed() {
            for i in T1..T3 {
                self.word_op(WADD, 0, i, i, i); // SCALARS leaves halves
                self.word_op(REDUCE, 0, i, i, N);
            }
            if self.field.kind == Kind::Avx2384 {
                self.word_op(BASE, OPEN_BYTE, WORK, T2, POINT);
                self.word_op(TIMES, OPEN_BYTE, POINT, T1, POINT);
                for i in 0..6 {
                    let at = if i < 3 { WORK + i } else { POINT + i - 3 };
                    self.word_op(REDUCE, 0, at, at, P);
                }
                self.emit(END, 0, 0, 0, 0);
                start = self.save(words, start);
                for i in 0..3 {
                    self.set(SECOND.elem(i), WORK + i);
                    self.set(RESULT.elem(i), POINT + i);
                }
                self.projective(JAC, SECOND);
                self.projective(JAC, RESULT);
            } else {
                let form = self.by_routine(BASE, T2, SECOND.slice(0, 3));
                self.projective(form, SECOND);
                let form = self.by_routine(TIMES, T1, RESULT.slice(0, 3));
                self.projective(form, RESULT);
            }
            self.join_points();
        }
        self.emit(END, 0, 0, 0, 0);
        start
    }

    fn point_check(&mut self) {
        if self.field.routed() {
            self.begin();
            self.on_curve();
        }
        self.emit(END, 0, 0, 0, 0);
    }

    /// Moves what was written to word at of words, and returns the word behind it.
    fn save(&mut self, words: &mut [u64], at: usize) -> usize {
        let n = self.length;
        put(words, at, &self.op[..n]);
        self.length = 0;
        at + n
    }

    /// Writes SIGN, by routines or not. WMUL works in place: the call's copies of RR and HALF become d·R and k/2.
    fn sign(&mut self, secret: &Shape, by: bool) {
        self.begin();
        self.scalar(T0, 0);
        self.wmul(RR, T0);
        self.scalar(T0, 1);
        let pair = by && self.field.divides();
        let (s, w) = if pair { (T3, T3) } else { (T1, HALF) };
        let end = if by { byte_of(BASE) } else { 1 };
        if !pair {
            self.wmul(HALF, T0);
        }
        if pair {
            self.divided(BASE, T0, PAIR);
        } else if by {
            self.whole(BASE, T0, false);
        } else {
            self.multiple(secret, HALF, false, false, true); // HALF becomes R/k
        }
        self.word_op(REDUCE, 0, T0, T0, N); // r
        self.wmul(RR, T0);
        self.word_op(REDUCE, 0, T2, T2, N);
        self.word_op(WADD, 0, s, RR, T2);
        self.word_op(REDUCE, 0, s, s, N);
        if !pair && by {
            self.invert(HALF, HALF, N, false); // R/k
        }
        self.wmul(T1, w); // s = (e + r·d)/k
        self.word_op(CHECK, 0, 0, T0, N);
        self.word_op(CHECK, 0, 0, T1, N);
        self.store(true, end);
    }

    fn times_key(&mut self) {
        if self.field.routed() {
            self.word_op(WADD, 0, T3, T1, T1);
            self.word_op(REDUCE, 0, T3, T3, N);
            let form = self.by_routine(TIMES, T3, RESULT.slice(0, 3));
            self.projective(form, RESULT);
        }
        self.emit(END, 0, 0, 0, 0);
    }

    /// Writes KEY_BY, ECDH_BY or SIGN_BY.
    fn by(&mut self, i: usize, secret: &Shape) {
        let code = if i == ECDH_BY { TIMES } else { BASE };
        if !self.field.routed() {
            self.emit(END, 0, 0, 0, 0);
        } else if i == SIGN_BY {
            self.sign(secret, true);
        } else {
            self.begin();
            self.scalar(T0, 0);
            if code == TIMES {
                self.scale_point();
            }
            self.whole(code, T0, i == KEY_BY);
            self.store(i == KEY_BY, byte_of(code));
        }
    }

    /// Returns where each program starts, with the end of the last, then made and windows.
    fn write_programs(
        &mut self,
        c: &Parameters,
        words: &mut [u64],
    ) -> ([usize; PROGRAMS + 1], usize, [usize; 2]) {
        let ([public, secret, once, alone], mut start) = (&c.shapes, [0; PROGRAMS + 1]);
        for i in PUBLIC_KEY..SIGN {
            self.begin();
            self.scalar(T0, 0);
            let mut at = start[i];
            self.wmul(T0, HALF);
            if i == ECDH && c.method & 255 > 0 {
                let w = Windows::new(c.method & 255, self.field.bits);
                self.window_points(&w);
                at = self.save(words, at);
                self.window_sum(&w);
                at = self.save(words, at);
                self.window_end(&w);
                self.coordinates(T0, false, false, false);
            } else {
                self.multiple(
                    if i == ECDH { once } else { secret },
                    T0,
                    i == ECDH_PREPARED,
                    i == PUBLIC_KEY,
                    false,
                );
            }
            self.store(i == PUBLIC_KEY, 1);
            start[i + 1] = self.save(words, at);
        }
        self.sign(secret, false);
        start[SCALARS] = self.save(words, start[SIGN]);
        self.begin();
        self.scalar(T0, 0);
        self.scalar(T1, 1);
        self.invert(T1, T1, N, true);
        self.word_op(REDUCE, 0, T2, T2, N);
        self.wmul(T2, T1);
        self.wmul(T1, T0);
        self.emit(END, 0, 0, 0, 0);

        start[PREPARED] = self.save(words, start[SCALARS]);
        start[PREPARED_SUM] =
            start[PREPARED] + self.sum(public, [T2, T1], RESULT, false, once, false);
        self.get(T3, RESULT.elem(2));
        self.emit(END, 0, 0, 0, 0);

        start[ONCE_BOTH] = self.save(words, start[PREPARED]);
        start[ONCE_BOTH_SUM] =
            start[ONCE_BOTH] + self.sum(alone, [T2, T1], RESULT, false, once, true);
        self.get(T3, RESULT.elem(2));
        self.emit(END, 0, 0, 0, 0);

        start[ONCE_KEY] = self.save(words, start[ONCE_BOTH]);
        self.sum(once, [T1; 2], RESULT, true, once, false);
        self.emit(END, 0, 0, 0, 0);

        start[ONCE_G] = self.save(words, start[ONCE_KEY]);
        start[ONCE_G_SUM] = start[ONCE_G] + self.sum(alone, [T2; 2], SECOND, true, once, false);
        self.join_points();
        self.emit(END, 0, 0, 0, 0);

        start[COMPARE] = self.save(words, start[ONCE_G]);
        self.set(SECOND.elem(0), T0);
        self.mul(SECOND.elem(0), SECOND.elem(0), RESULT.elem(2));
        self.sub(SECOND.elem(0), RESULT.elem(0), SECOND.elem(0));
        self.get(T3, SECOND.elem(0));
        self.get(T2, RESULT.elem(2));
        self.emit(END, 0, 0, 0, 0);

        start[ON_CURVE] = self.save(words, start[COMPARE]);
        let y = RESULT.elem(2);
        self.begin();
        self.set(RESULT.elem(0), T0);
        self.set(RESULT.elem(1), T1);
        self.add(RESULT.elem(1), RESULT.elem(1), RESULT.elem(1));
        self.plane_enter(Frame(PLANE.at + PLANE.n), PLANE.slice(4, 8), RESULT, y);
        self.set(RESULT.elem(3), T3);
        self.sub(y, y, RESULT.elem(3));
        self.get(T3, y);
        self.emit(END, 0, 0, 0, 0);

        start[ONCE_COMB] = self.save(words, start[ON_CURVE]);
        let made = self.new_comb(once, &mut [], true);
        self.emit(END, 0, 0, 0, 0);

        start[ROUTINE_SUM] = self.save(words, start[ONCE_COMB]);
        start[ROUTINE_SUM] = self.routine_sum(words, start[ROUTINE_SUM]);
        start[POINT_CHECK] = self.save(words, start[ROUTINE_SUM]);
        self.point_check();
        start[TIMES_KEY] = self.save(words, start[POINT_CHECK]);
        self.times_key();
        start[KEY_BY] = self.save(words, start[TIMES_KEY]);
        for i in KEY_BY..PROGRAMS {
            self.by(i, secret);
            start[i + 1] = self.save(words, start[i]);
        }
        if c.method & 255 == 0 {
            return (start, made, [0; 2]);
        }
        let (w, at) = (
            Windows::new(c.method & 255, self.field.bits),
            start[PROGRAMS] + 27,
        );
        let k = w.constants(&c.constants[SLOT * N..], self.field.bits.div_ceil(64));
        put(words, start[PROGRAMS], k.as_flattened()); // they stand before the program for the tables
        let entries = self.window_tables(&w, once);
        self.emit(END, 0, 0, 0, 0);
        start[PROGRAMS] = self.save(words, at);
        (start, made, [at, entries])
    }
}

impl Shape {
    /// Also writes its offset to the constants k.
    fn new(f: &Field, method: usize, i: usize, n: &Words, k: &mut [u64]) -> Shape {
        let (given, other) = (
            SHAPES[f.bits / 521][(f.unit == 1) as usize][i],
            layout(f, method),
        );
        let [columns, count, join, shift] = match other {
            Some(other) if i == SECRET => other,
            _ => [given[0], given[1], FROM_START, 0],
        };
        // With spare places the sum of two combs begins at the top too; ALONE reads the start. Without them anyone could
        // make its first step fail, and verification slow.
        let spare = columns * (f.bits.div_ceil(columns) - 1) >= f.bits - 1;
        let mut s = Shape {
            columns,
            teeth: f.bits.div_ceil(columns),
            count,
            secret: i != PUBLIC,
            sides: if i == PUBLIC { 2 } else { 1 },
            once: i == ONCE,
            offset: OFFSET + i,
            at: [0; 18],
            join: if i == PUBLIC && other.is_some() && spare {
                FROM_TOP
            } else {
                join
            },
            shift,
        };
        for m in 0..count {
            s.at[m + 1] = s.at[m] + f.entry * (1 << (s.first(m + 1) - s.first(m) - 1));
        }
        if !s.once {
            // the start
            s.at[count + 1] = s.at[count]
                + (join == FROM_START) as usize * f.entry * if s.secret { f.least } else { 1 };
        }
        let bare = shift_right(sub(&power(columns * s.teeth), n).0, 1);
        let offset = if shift > 0 {
            // half of 2^shift is taken off, and the sign of that tooth is + in the last column alone
            sub(
                &add(&bare, &power(columns * s.teeth + columns - 1)),
                &power(shift - 1),
            )
            .0
        } else if join == FROM_START {
            sub(&bare, &power(columns)).0
        } else {
            bare
        };
        put(k, SLOT * s.offset, &offset);
        if i == PUBLIC {
            put(k, SLOT * BARE, &bare);
        }
        s
    }
}

impl Parameters {
    fn new(bits: usize, cpu: Cpu, method: usize) -> Parameters {
        let (mut f, words) = (Field::choose(bits, cpu), bits.div_ceil(64));
        if method != 0 {
            f.set = 0; // other methods run without routines
        }
        let [p, n, b, ..] = PARAMETERS[bits / 521];
        let (mut k, twice) = ([0; SLOT * CONSTANTS], reduce(&add(&b, &b), &p));
        new_modulus(&mut k[SLOT * P..], p, 0, f.limbs);
        new_modulus(&mut k[SLOT * N..], n, 64 * words - 1, f.limbs); // INVERT gives R/2x for the R by which WMUL divides
        put(&mut k, SLOT * HALF, &power_of_two(64 * words - 1, &n));
        put(&mut k, SLOT * RR, &power_of_two(128 * words, &n));
        k[SLOT * ONE] = 1;
        let public = Shape::new(&f, method, PUBLIC, &n, &mut k);
        let secret = Shape::new(&f, method, SECRET, &n, &mut k);
        let once = Shape::new(&f, method, ONCE, &n, &mut k);
        put(&mut k, SLOT * HALF_Y, &shift_right(add(&p, &power(0)), 1)); // y = N/2
        k[CPU] = cpu.0 as u64;
        k[MODE] = (cpu.0 & (Cpu::DIT | Cpu::SB | Cpu::PAIRS)) as u64;
        let has = |bit: u32| (cpu.0 & bit != 0) as u64;
        k[PACE] =
            COLD + has(Cpu::PACED) * PACED + has(Cpu::WIDE) * WIDE + has(Cpu::SPACED) * SPACED;
        k[CHOICE] = f.choice();
        Parameters {
            field: f,
            method,
            shapes: [
                public,
                secret,
                once,
                Shape {
                    sides: 1,
                    join: FROM_START,
                    ..public
                },
            ],
            constants: k,
            b: reduce(&add(&twice, &twice), &p),
        }
    }

    /// Fills in the constants.
    fn memory<'w>(&self, p: &'w mut Program) -> &'w mut Memory {
        put(&mut p.m.0, 0, &self.constants);
        &mut p.m
    }

    /// The same for calls on kept tables, which are short.
    fn memory_for_tables<'w>(&self, p: &'w mut Program) -> &'w mut Memory {
        let m = self.memory(p);
        if self.field.bits == 521 {
            m.0[PACE] = also(m.0[PACE], m.0[CPU], SHORT_AT, TO_WIDE);
        }
        m.0[PACE] = also(
            m.0[PACE],
            m.0[CPU],
            MIXED_AT,
            if self.field.bits == 384 {
                TO_WIDE
            } else {
                TO_PACED
            },
        );
        if self.field.bits == 384 {
            m.0[PACE] &= !PACED; // too short to lower the clock
        }
        m
    }

    /// The same for calls of G. With MIXED the routine is paced as the tables are: else [k]P behind it lowers the clock.
    fn memory_for_base<'w>(&self, p: &'w mut Program) -> &'w mut Memory {
        if !self.field.has(BASE) {
            return self.memory_for_tables(p);
        }
        let m = self.memory(p);
        self.lean(m, NO_INVERT);
        m.0[PACE] = also(m.0[PACE], m.0[CPU], MIXED_AT, TO_PACED);
        m
    }

    /// Calls of routines ask for less code.
    fn lean(&self, m: &mut Memory, more: u64) {
        if self.field.divides() {
            m.0[PACE] |= NO_LOOPS | more | given(m.0[CPU], MIXED_AT, TO_RUNS);
        }
    }

    /// The same for verification by routines.
    fn lean_for_sum(&self, m: &mut Memory) {
        m.0[PACE] = also(m.0[PACE], m.0[CPU], MIXED_AT, TO_RUNS);
        if self.field.sums() {
            self.lean(m, 0);
        }
    }

    /// Two inversions at once, on AMD in 512 bits; those lower the clock of Intel's cores.
    fn pair(&self, m: &mut Memory) {
        m.0[PACE] = also(m.0[PACE], m.0[CPU], AVX2_AT, TO_WIDE_PAIR);
        if !self.field.has(BASE) {
            m.0[PACE] = also(m.0[PACE], m.0[CPU], IFMA_AT, TO_PAIRED);
        }
    }

    /// Two combs take long enough to lower the clock of the core that has MIXED and, on P-521, of the one that has SHORT.
    fn pace_two_combs(&self, m: &mut Memory) {
        if self.field.bits == 521 {
            m.0[PACE] = also(m.0[PACE], m.0[CPU], SHORT_AT, TO_PACED);
        }
        m.0[PACE] = also(m.0[PACE], m.0[CPU], MIXED_AT, TO_PACED);
    }

    /// Sets T2 to the leftmost bits of the digest, as many as n has.
    fn digest_of(&self, m: &mut Memory, digest: &[u8]) {
        let n = digest.len().min(self.field.bits.div_ceil(8));
        self.field.run(
            &[LOAD | (n << 8 | (SLOT * T2) << 16) as u64, END],
            m,
            &[],
            (digest, &[]),
            &mut [],
        );
        drain();
        m.0[PACE] &= !COLD;
        if 8 * n > self.field.bits {
            m.set_slot(T2, shift_right(m.slot(T2), 8 * n - self.field.bits));
        }
    }
}

impl<'a, const L: usize> Curve<'a, L> {
    /// Writes the programs and the tables of the generator to CURVE_WORDS words, in some milliseconds. Fails if there are
    /// fewer.
    pub fn new(words: &'a mut [u64], w: &mut Work, cpu: Cpu) -> Result<Self, Error> {
        Self::with(words, w, cpu, METHOD)
    }

    /// The same with another [crate::fastp::method] for ecdh, or one of COMB_START to COMB_FOURS, or their sum, for
    /// comparison. Results do not depend on it; 0 is what new takes.
    pub fn with(
        words: &'a mut [u64],
        w: &mut Work,
        cpu: Cpu,
        method: usize,
    ) -> Result<Self, Error> {
        check(method & 255 <= CHAINS.len() && method >> 8 <= COMB_FOURS >> 8)?;
        let bits = const {
            if L == 48 {
                384
            } else if L == 66 {
                521
            } else {
                panic!("L is 48 or 66")
            }
        };
        let (c, start) = (
            Parameters::new(bits, cpu, method),
            aligned(words, CURVE_WORDS)?,
        );
        let words = &mut words[start..];
        w.p.open(c.field, false);
        let (start, made, windows) = w.p.write_programs(&c, words);
        let (programs, tables) = words.split_at_mut((start[PROGRAMS] + 7) & !7);
        let (public, secret) =
            tables.split_at_mut((c.shapes[PUBLIC].at[c.shapes[PUBLIC].count + 1] + 7) & !7);
        let bare = Self::without_base(c, programs, start, made);
        let [.., x, y] = PARAMETERS[bits / 521];
        bare.comb_of(&mut w.p, PUBLIC, public, [x, y], &[0; 32], false)?;
        bare.comb_of(&mut w.p, SECRET, secret, [x, y], &[0; 32], false)?;
        Ok(Curve {
            public,
            secret,
            windows,
            ..bare
        })
    }

    fn without_base(
        c: Parameters,
        programs: &'a [u64],
        start: [usize; PROGRAMS + 1],
        made: usize,
    ) -> Self {
        Curve {
            c,
            programs,
            start,
            made,
            windows: [0; 2],
            public: &programs[..0],
            secret: &programs[..0],
        }
    }

    /// Leaves the state of a public point in PLANE, or fails off the curve.
    fn enter(&self, m: &mut Memory, point: [Words; 2], seed: &[u8; 32]) -> Result<(), Error> {
        check(sub(&point[0], &m.slot(P)).1 != 0)?;
        check(sub(&point[1], &m.slot(P)).1 != 0)?;
        m.set_slot(T0, point[0]);
        m.set_slot(T1, point[1]);
        m.set_slot(T3, self.c.b);
        factor(m, |i| seed_word(seed, i));
        self.step(ON_CURVE, m, &[]);
        check(is_zero(&m.slot(T3)))
    }

    /// Writes the constants and the comb of a public point, over the factor of seed if blind or ONCE, or fails off the curve.
    fn comb_of(
        &self,
        p: &mut Program,
        shape: usize,
        tables: &mut [u64],
        point: [Words; 2],
        seed: &[u8; 32],
        blind: bool,
    ) -> Result<(), Error> {
        let m = self.c.memory(p);
        if shape == BARE_POINT {
            check(sub(&point[0], &m.slot(P)).1 != 0)?;
            check(sub(&point[1], &m.slot(P)).1 != 0)?;
            m.set_slot(T3, self.c.b);
            factor(m, |i| seed_word(seed, i));
            m.set_slot(T0, point[0]);
            m.set_slot(T1, point[1]);
            m.set_slot(POINT, point[0]); // on_curve will check it
            m.set_slot(POINT + 1, point[1]);
            m.set_slot(POINT + 2, power(0));
            return Ok(());
        }
        self.enter(m, point, seed)?;
        let s = &self.c.shapes[shape];
        if s.once && blind && self.windows[0] > 0 {
            let ([at, made], w) = (
                self.windows,
                Windows::new(self.c.method & 255, self.c.field.bits),
            );
            self.c
                .field
                .run(&self.programs[at..], m, &[], (&[], &[]), &mut []);
            self.c.field.write_windows(m, &w, s, tables, made);
            put(&mut m.0, SLOT * T1, &self.programs[at - 27..at - 18]);
            put(&mut m.0, SLOT * SQUARE, &self.programs[at - 18..at - 9]);
            put(&mut m.0, SLOT * ONES, &self.programs[at - 9..at]);
        } else if s.once {
            self.step(ONCE_COMB, m, &[]);
            self.c.field.write_once(m, s, tables, self.made);
        } else {
            p.open(self.c.field, true);
            p.new_comb(s, tables, blind);
        }
        Ok(())
    }

    /// Says whether the program passed its checks.
    fn call(
        &self,
        program: usize,
        m: &mut Memory,
        tables: &[u64],
        input: (&[u8], &[u8]),
        out: &mut [u8],
    ) -> bool {
        let program = &self.programs[self.start[program]..];
        prefetch(&program[..program.len().min(256)]);
        let passed = self.c.field.run(program, m, tables, input, out);
        m.0[PACE] &= !COLD;
        passed
    }

    fn run(
        &self,
        program: usize,
        m: &mut Memory,
        tables: &[u64],
        input: (&[u8], &[u8]),
        out: &mut [u8],
    ) -> Result<(), Error> {
        check(self.call(program, m, tables, input, out))
    }

    /// Runs a program without CHECK, which cannot fail.
    fn step(&self, program: usize, m: &mut Memory, tables: &[u64]) {
        self.call(program, m, tables, (&[], &[]), &mut []);
    }

    /// Runs END 1, for calls that have read a seed but run no program that clears.
    fn clear(&self, m: &mut Memory) {
        self.c
            .field
            .run(&[END | 1 << 8], m, &[], (&[], &[]), &mut []);
    }

    /// If blind, writes the seed of a peer and clears.
    fn keep(&self, m: &mut Memory, words: &mut [u64], seed: &[u8; 32], blind: bool) {
        if blind {
            four_words(words, |i| seed_word(seed, i));
            wipe(&mut m.0[FIELD_AT..]); // the seed follows from the powers of the factor
            self.clear(m);
        }
    }

    /// Returns what programs on G take as tables.
    fn base(&self) -> &[u64] {
        if self.c.field.has(BASE) {
            self.c.field.text()
        } else {
            self.secret
        }
    }

    /// Fails unless d is in [1, n − 1].
    pub fn public_key(&self, w: &mut Work, d: &Secret<L>) -> Result<Point<L>, Error> {
        drain();
        let mut point = [[0; L]; 2];
        let (program, tables) = (self.c.field.either(BASE, KEY_BY, PUBLIC_KEY), self.base());
        #[cfg(secp521r1_ct)]
        check(ct_probe::public(self.call(
            program,
            self.c.memory_for_base(&mut w.p),
            tables,
            (&d.0, &[]),
            point.as_flattened_mut(),
        )))?;
        #[cfg(not(secp521r1_ct))]
        self.run(
            program,
            self.c.memory_for_base(&mut w.p),
            tables,
            (&d.0, &[]),
            point.as_flattened_mut(),
        )?;
        Ok(Point(point))
    }

    /// Makes the comb of the point for ECDH, or checks it for TIMES.
    fn peer_point(&self, w: &mut Work, point: &Point<L>, seed: &Seed) -> Result<(), Error> {
        if self.c.field.routine(TIMES).number == 0 {
            return self.comb_of(&mut w.p, ONCE, &mut w.once, point.words(), &seed.0, true);
        }
        let made = self.comb_of(&mut w.p, BARE_POINT, &mut [], point.words(), &seed.0, true);
        self.c.lean(&mut w.p.m, NO_INVERT);
        made?;
        self.run(POINT_CHECK, &mut w.p.m, &[], (&[], &[]), &mut [])
    }

    /// Sets shared to the x-coordinate of d·point. Fails, with zeros, unless d is in range and the point on the curve.
    /// Without a routine the doublings come first, on public data, and make a small comb (chapter 4).
    pub fn ecdh(
        &self,
        w: &mut Work,
        shared: &mut Secret<L>,
        d: &Secret<L>,
        point: &Point<L>,
        seed: &Seed,
    ) -> Result<(), Error> {
        drain();
        if let Err(e) = self.peer_point(w, point, seed) {
            self.clear(&mut w.p.m);
            shared.0.fill(0);
            return Err(e);
        }
        let program = self.c.field.either(TIMES, ECDH_BY, ECDH);
        self.run(program, &mut w.p.m, &w.once, (&d.0, &[]), &mut shared.0)
    }

    /// k is uniform, or from RFC 6979, and is never used for two digests. Fails unless d and k are in range, and if r or s
    /// is zero.
    pub fn sign(
        &self,
        w: &mut Work,
        d: &Secret<L>,
        k: &Secret<L>,
        digest: &[u8],
    ) -> Result<Signature<L>, Error> {
        drain();
        let (mut signature, m) = ([[0; L]; 2], self.c.memory_for_base(&mut w.p));
        self.c.pair(m);
        self.c.digest_of(m, digest);
        let (program, tables) = (self.c.field.either(BASE, SIGN_BY, SIGN), self.base());
        self.run(
            program,
            m,
            tables,
            (&d.0, &k.0),
            signature.as_flattened_mut(),
        )?;
        Ok(Signature(signature))
    }

    fn scalars(
        &self,
        m: &mut Memory,
        digest: &[u8],
        signature: &Signature<L>,
    ) -> Result<(), Error> {
        self.c.digest_of(m, digest);
        self.run(SCALARS, m, &[], (&signature.0[0], &signature.0[1]), &mut [])
    }

    /// Compares the x-coordinate of the sum with r, and with r + n if that is below p. It refuses F = 0.
    fn compare(&self, m: &mut Memory) -> Result<(), Error> {
        check(in_range(&m.slot(T0), &m.slot(P)) != 0)?;
        self.step(COMPARE, m, &[]);
        if is_zero(&m.slot(T3)) {
            return check(!is_zero(&m.slot(T2)));
        }
        m.set_slot(T0, add(&m.slot(T0), &m.slot(N)));
        self.compare(m)
    }

    /// The verifier makes the digest from the message: anyone can make a digest and a signature that pass under any key.
    pub fn verify(
        &self,
        w: &mut Work,
        point: &Point<L>,
        digest: &[u8],
        signature: &Signature<L>,
    ) -> Result<(), Error> {
        if self.c.field.has(TIMES) || self.c.field.opens() {
            self.comb_of(
                &mut w.p,
                BARE_POINT,
                &mut [],
                point.words(),
                &[0; 32],
                false,
            )?;
            let m = &mut w.p.m;
            self.c.lean_for_sum(m);
            self.run(POINT_CHECK, m, &[], (&[], &[]), &mut [])?;
            self.scalars(m, digest, signature)?;
            if !is_zero(&m.slot(T2)) && self.sum_by(m) && !is_zero(&m.slot(T3)) {
                return self.compare(m);
            } // else inconclusive
        }
        self.verify_once(w, point, digest, signature)
    }

    /// Sums by routines, with the comb of G if there is none for BASE. Says whether the checks have passed.
    fn sum_by(&self, m: &mut Memory) -> bool {
        if self.c.field.opens() {
            let program = &self.programs[self.start[ROUTINE_SUM] - OPEN_WORDS..];
            Field {
                kind: Kind::Open384,
                ..self.c.field
            }
            .run(program, m, &[], (&[], &[]), &mut []);
            return self.call(ROUTINE_SUM, m, self.c.field.text(), (&[], &[]), &mut []);
        }
        if self.c.field.sums() {
            return self.call(ROUTINE_SUM, m, self.c.field.text(), (&[], &[]), &mut []);
        }
        self.step(TIMES_KEY, m, &[]);
        self.step(ONCE_G, m, &[]);
        pick(
            &self.c.field,
            m,
            &self.c.shapes[ALONE],
            (self.public, self.public),
        );
        self.call(ONCE_G_SUM, m, &[], (&[], &[]), &mut [])
    }

    /// Verifies by a comb of the point.
    fn verify_once(
        &self,
        w: &mut Work,
        point: &Point<L>,
        digest: &[u8],
        signature: &Signature<L>,
    ) -> Result<(), Error> {
        self.comb_of(&mut w.p, ONCE, &mut w.once, point.words(), &[0; 32], false)?;
        let (m, tables) = (&mut w.p.m, &w.once);
        self.scalars(m, digest, signature)?;
        self.step(ONCE_BOTH, m, &[]);
        pick(
            &self.c.field,
            m,
            &self.c.shapes[ALONE],
            (self.public, self.public),
        );
        self.step(ONCE_BOTH_SUM, m, tables);
        if is_zero(&m.slot(T3)) {
            self.apart(m, tables)?; // inconclusive: a multiple of the key met one of G
        }
        self.compare(m)
    }

    /// Sums the multiples of G and of the key, which alone cannot fail, and adds them with care, unless e = 0. It fails if
    /// the sum is the point at infinity. T1 is not zero.
    fn apart(&self, m: &mut Memory, tables: &[u64]) -> Result<(), Error> {
        self.step(ONCE_KEY, m, tables);
        if !is_zero(&m.slot(T2)) {
            self.step(ONCE_G, m, &[]);
            pick(
                &self.c.field,
                m,
                &self.c.shapes[ALONE],
                (self.public, self.public),
            );
            self.run(ONCE_G_SUM, m, &[], (&[], &[]), &mut [])?;
            if is_zero(&m.slot(T3)) {
                check(is_zero(&m.slot(T2)))?; // else the sum is the point at infinity
                m.set_slot(T1, plus(&m.slot(T1), &m.slot(T1), &m.slot(N))); // the two points are equal
                self.step(ONCE_KEY, m, tables);
            }
        }
        Ok(())
    }

    fn prepare<T: AsMut<[u64]>>(
        &self,
        w: &mut Work,
        mut words: T,
        enough: usize,
        shape: usize,
        point: &Point<L>,
        seed: &[u8; 32],
        blind: bool,
    ) -> Result<Comb<T>, Error> {
        let tables = words.as_mut();
        let start = aligned(tables, enough)?;
        let made = self.comb_of(
            &mut w.p,
            shape,
            &mut tables[start..],
            point.words(),
            seed,
            blind,
        );
        self.keep(
            &mut w.p.m,
            &mut tables[start + SEED_AT..],
            if made.is_ok() { seed } else { &[0; 32] },
            blind,
        );
        made?;
        Ok(Comb {
            words,
            start,
            field: self.c.field.kind,
            method: self.c.method >> 8,
        })
    }

    fn tables<'t>(
        &self,
        comb: &'t Comb<impl AsRef<[u64]>>,
        enough: usize,
    ) -> Result<&'t [u64], Error> {
        let words = comb.words.as_ref();
        check(words.len() >= enough)?;
        check(comb.field == self.c.field.kind)?;
        check(comb.method == self.c.method >> 8)?;
        Ok(&words[comb.start..])
    }

    /// Writes to PEER_WORDS words, which the peer keeps. Fails if there are fewer, or the point is not on the curve.
    pub fn prepare_peer<T: AsMut<[u64]>>(
        &self,
        w: &mut Work,
        words: T,
        point: &Point<L>,
        seed: &Seed,
    ) -> Result<Peer<L, T>, Error> {
        Ok(Peer(self.prepare(
            w, words, PEER_WORDS, SECRET, point, &seed.0, true,
        )?))
    }

    /// As ecdh. Fails also for a peer from a curve with another field or layout.
    pub fn ecdh_prepared(
        &self,
        w: &mut Work,
        shared: &mut Secret<L>,
        d: &Secret<L>,
        peer: &Peer<L, impl AsRef<[u64]> + AsMut<[u64]>>,
    ) -> Result<(), Error> {
        drain();
        // The machine writes zeros if it fails. Zeros written here ahead of it showed in its time on Zen 4.
        let Ok(tables) = self.tables(&peer.0, PEER_WORDS) else {
            shared.0.fill(0);
            return Err(Error);
        };
        let m = self.c.memory_for_tables(&mut w.p);
        // Copied word by word, the last word stays in a register that the next call pushes.
        m.set_slot(T2, [0, 0, 0, 0, 1, 0, 0, 0, 0]);
        put(&mut m.0, SLOT * T2, &tables[SEED_AT..SEED_AT + 4]);
        self.run(ECDH_PREPARED, m, tables, (&d.0, &[]), &mut shared.0)
    }

    /// Writes to KEY_WORDS words, which the key keeps, and fails as prepare_peer does. Threads share a curve and a key, and have a Work each:
    ///
    /// ```text
    /// use {fastp::*, std::cell::RefCell, std::sync::LazyLock};
    /// static CURVE: LazyLock<P521> =
    ///     LazyLock::new(|| P521::new(vec![0; CURVE_WORDS].leak(), &mut Box::new(Work::new()), Cpu::detect()).unwrap());
    /// thread_local!(static WORK: RefCell<Box<Work>> = RefCell::default());
    ///
    /// fn checker(point: &[u8]) -> Result<impl Fn(&[u8], &[u8]) -> Result<(), Error> + Send + Sync, Error> {
    ///     let key = CURVE.prepare_key(&mut Box::new(Work::new()), vec![0; KEY_WORDS], &point.try_into()?)?;
    ///     Ok(move |digest: &[u8], rs: &[u8]| WORK.with_borrow_mut(|w| CURVE.verify_prepared(w, &key, digest, &rs.try_into()?)))
    /// }
    /// assert!(checker(&[0; 132]).is_err());
    /// ```
    pub fn prepare_key<T: AsMut<[u64]>>(
        &self,
        w: &mut Work,
        words: T,
        point: &Point<L>,
    ) -> Result<Key<L, T>, Error> {
        Ok(Key(
            self.prepare(w, words, KEY_WORDS, PUBLIC, point, &[0; 32], false)?,
            *point,
        ))
    }

    /// As verify. Fails also for a key from a curve with another field or layout.
    pub fn verify_prepared(
        &self,
        w: &mut Work,
        key: &Key<L, impl AsRef<[u64]>>,
        digest: &[u8],
        signature: &Signature<L>,
    ) -> Result<(), Error> {
        let tables = self.tables(&key.0, KEY_WORDS)?;
        let m = self.c.memory_for_tables(&mut w.p);
        self.c.pace_two_combs(m);
        self.scalars(m, digest, signature)?;
        self.step(PREPARED, m, &[]);
        pick(
            &self.c.field,
            m,
            &self.c.shapes[PUBLIC],
            (self.public, tables),
        );
        self.step(PREPARED_SUM, m, &[]);
        if !is_zero(&m.slot(T3)) {
            return self.compare(m);
        }
        // Inconclusive (chapter 8). Whoever can aim at this knows the private key.
        self.verify(w, &key.1, digest, signature)
    }
}

#[path = "public.rs"]
pub(crate) mod public;
