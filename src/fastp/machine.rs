//! The code that handles secrets is a small machine. curve.rs and the files below it write programs for it, which
//! depend on no key, point or signature. words.rs runs them, and is the reference for the assembly that runs them
//! faster. c/machine.h defines the instructions.
use crate::fastp::arch::opaque;
use crate::fastp::modulus::{self as w, number, put};

pub type Code = u64;
/// Numbers names in turn.
macro_rules! numbers {
    ($t:ty, $n:expr; $a:ident $($b:ident)*) => { pub const $a: $t = $n; numbers!($t, $n + 1; $($b)*); };
    ($t:ty, $n:expr;) => {};
}
pub(crate) use numbers;
numbers!(Code, 0; END CHECK LOAD STORE WADD REDUCE WMUL INVERT DIGITS SET GET MUL MULBY SQR ADD SUB MOV FILL SCAN REPEAT NEXT TWICE STEP CHORD CHORDBY);
numbers!(Code, CHORDBY + 4; PLUS MINUS LESS BASE TIMES DIVIDE PAIR ASK); // three numbers are unused

// The memory, in words: slots for numbers, 16-bit digits, scratch for the units, then the elements of the field.
pub const SLOT: usize = 10;
pub const SLOTS: usize = 25;
pub const DIGITS_AT: usize = SLOT * SLOTS;
pub const FIELD_AT: usize = DIGITS_AT + 54 + 200;
pub const CAPACITY: usize = 600;
pub const MEMORY: usize = FIELD_AT + 12 * CAPACITY;
// The slots: constants of the curve first. Sums keep their signs in WORK and the next slot; INVERT may overwrite WORK.
pub const P: usize = 0;
pub const N: usize = 4;
numbers!(usize, 8; HALF RR ONE ZERO HALF_Y OFFSET); // OFFSET: a slot for each of three shapes
numbers!(usize, OFFSET + 3; BARE CONSTANTS); // the offset of PUBLIC without the start
numbers!(usize, CONSTANTS; T0 T1 T2 T3 WORK);
pub const CPU: usize = SLOT * ONE + 9; // the spare word of a slot holds what the processor offers
pub const MODE: usize = SLOT * HALF_Y + 9; // the bits of it that the AArch64 assembly reads
pub const PACE: usize = SLOT * ZERO + 9; // how the x86-64 assembly runs this call, by these bits
pub const CHOICE: usize = SLOT * BARE + 9; // pages to clear behind BASE and TIMES, their routines, zeros, BASE in doubles, KiB to load
pub const PACED: u64 = 1;
pub const WIDE: u64 = 2;
pub const COLD: u64 = 4; // until a first run has asked for the code
pub const RUNS: u64 = 256; // spaces the products of TIMES on P-521
pub const PAIRED: u64 = 16; // two secret INVERTs in a row run as one
pub const SPACED: u64 = 8;
pub const NO_LOOPS: u64 = 32; // code not to ask for
pub const NO_INVERT: u64 = 64;
pub const WIDE_PAIR: u64 = 128; // such a pair, and PAIR, run in 512 bits

#[repr(C, align(64))]
pub struct Memory(pub [u64; MEMORY]);

impl Memory {
    pub fn number(&self, at: usize) -> w::Words {
        number(&self.0, at)
    }
    pub fn set_number(&mut self, at: usize, x: w::Words) {
        put(&mut self.0, at, &x)
    }
    pub fn slot(&self, i: usize) -> w::Words {
        self.number(SLOT * i)
    }
    pub fn set_slot(&mut self, i: usize, x: w::Words) {
        self.set_number(SLOT * i, x)
    }
    /// A digit has 15 bits. The bit above is a tag, see digit in machine.h.
    pub fn digit(&self, i: usize) -> u64 {
        self.0[DIGITS_AT + i / 4] >> (i % 4 * 16) & 32767
    }
}

/// A Run names n consecutive elements of the field (vec in C).
#[derive(Clone, Copy, Default)]
pub struct Run {
    pub at: usize,
    pub n: usize,
}

#[inline(always)]
pub fn element<const L: usize>(w: &[u64], at: usize) -> &[u64; L] {
    w[at..].first_chunk().unwrap() // not try_into, with which the time of P-384 on Zen 4 varied with the data
}

/// Returns x and n of the entry that a public digit names, in a public table of size = 2^k entries: pick takes variable time.
pub fn entry<const L: usize>(t: &[u64], size: usize, digit: u64) -> (&[u64; L], &[u64; L]) {
    let at = 2 * L * ((digit >> 1) as usize & (size - 1));
    (element(t, at), element(t, at + L))
}

/// Returns the digits of 2k − n for the teeth lo to top in the columns j to j + 3, 16 bits each: an index, and below it 1
/// to negate. The signs are the bits of u = k + offset (chapter 5).
fn four(u: &w::Words, columns: usize, lo: usize, top: usize, j: usize) -> u64 {
    let (high, mut signs, mut digits) = (1u64 << (top - lo), 0u64, 0x8000_8000_8000_8000);
    for v in 0..top + 1 - lo {
        let place = columns * (top - v) + j;
        let tooth =
            u[place / 64] >> (place % 64) | u[(place / 64 + 1).min(8)] << 1 << (63 - place % 64);
        // the product moves bit i of four to bit 16i
        signs = signs << 1 | ((tooth & 15) * 0x2000_4000_8001) & 0x1_0001_0001_0001;
    }
    for k in 0..4 {
        let minus = opaque((signs & high).wrapping_sub(1) >> 63); // the top tooth is negative: complement the index and negate
        digits |= (((signs ^ minus.wrapping_neg()) & (high - 1)) << 1 | minus) << (16 * k);
        signs >>= 16;
    }
    digits
}

/// Digits lie four in a word. Those behind the last in its word are lost.
pub fn digits(m: &mut Memory, d: usize, u: &w::Words, columns: usize, lo: usize, top: usize) {
    let mut x = 0;
    for j in 0..columns {
        if j % 4 == 0 {
            x = four(u, columns, lo, top, j);
        }
        let (word, shift) = (&mut m.0[DIGITS_AT + (d + j) / 4], (d + j) % 4 * 16);
        *word = *word & ((1 << shift) - 1) | (x & 65535) << shift;
        x >>= 16;
    }
}
