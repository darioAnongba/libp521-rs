//! The fields, and the choice among them.
use crate::fastp::{
    Cpu, arch::ASSEMBLY, avx2, ifma, machine::*, mulx, neon, neon::*, p384::P384, p521::P521,
    routines::*, words,
};

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    P384,
    P521,
    Mulx384,
    Mulx521,
    Avx2384,
    Avx2521,
    Ifma384,
    Ifma521,
    Neon384,
    Neon521,
    Sve384,
    Sve521,
    Words384,
    Narrow384,
    Narrow521,
    Open384, // no field: the machine for public numbers, with routines in floating point
}

/// A field is a machine with its layout of elements and tables, as in c/machine.h, and the sizes of its curve.
#[derive(Clone, Copy)]
pub struct Field {
    pub kind: Kind,
    pub unit: usize,
    pub entry: usize,
    pub least: usize,
    pub last: Code,
    pub bits: usize,
    pub limbs: usize,
    pub passes: usize,
    pub set: usize, // of routines
}

const fn choose_set(kind: Kind, cpu: u32) -> usize {
    match kind {
        _ if cpu & Cpu::TUNED == 0 => PLAIN,
        Kind::Sve384 | Kind::Sve521 => [NEOVERSE_N3, NEOVERSE_V2][(cpu & Cpu::LANES != 0) as usize],
        Kind::Neon384 | Kind::Neon521 if cpu & Cpu::PAIRS == 0 => PLAIN,
        Kind::Neon384 | Kind::Neon521 | Kind::Words384 if cpu & Cpu::LANES != 0 => NEOVERSE_V1,
        Kind::Neon384 | Kind::Neon521 | Kind::Words384 => {
            [APPLE_M2, APPLE][(cpu & Cpu::WIDE != 0) as usize]
        }
        Kind::Ifma384 | Kind::Ifma521 => match () {
            _ if cpu & Cpu::AVX2 != 0 => [ZEN4, ZEN5][(cpu & Cpu::WIDE != 0) as usize],
            _ if cpu & Cpu::SHORT != 0 => GRANITE,
            _ if cpu & Cpu::PACED != 0 => SAPPHIRE,
            _ => [ICE_LAKE, EMERALD][(cpu & Cpu::MIXED != 0) as usize],
        },
        _ if cpu & Cpu::SPACED != 0 => PLAIN, // their loads step, which Granite Rapids would follow
        Kind::Mulx384 | Kind::Mulx521 => SKYLAKE,
        Kind::Avx2384 | Kind::Avx2521 if cpu & Cpu::PAIRS != 0 => ZEN2,
        Kind::Avx2384 | Kind::Avx2521 => ZEN3,
        _ => PLAIN,
    }
}

impl Field {
    pub const fn choose(bits: usize, cpu: Cpu) -> Field {
        let has = cpu.0 & ASSEMBLY;
        let (ifma, mulx, avx2) = (
            has & Cpu::IFMA != 0,
            has & Cpu::MULX != 0,
            has & Cpu::AVX2 != 0,
        );
        let (a64, sve2) = (has & Cpu::A64 != 0, has & Cpu::SVE2 != 0);
        let (kind, unit, entry, least, last) = match bits {
            384 if ifma && cpu.0 & Cpu::NARROW != 0 => (Kind::Narrow384, 1, 16, 8, CHORDBY),
            384 if ifma => (Kind::Ifma384, 1, 16, 8, CHORDBY),
            384 if mulx && avx2 => (Kind::Avx2384, 1, 16, 4, STEP),
            384 if mulx => (Kind::Mulx384, 6, 12, 4, STEP),
            384 if a64 && sve2 => (Kind::Sve384, 8, 16, 8, LESS),
            384 if a64 && cpu.0 & Cpu::PAIRS != 0 => (Kind::Words384, 6, 12, 8, STEP),
            384 if a64 => (Kind::Neon384, 8, 16, 8, LESS),
            384 => (Kind::P384, 6, 12, 4, TWICE),
            _ if ifma && cpu.0 & Cpu::NARROW != 0 => (Kind::Narrow521, 1, 22, 8, CHORDBY),
            _ if ifma => (Kind::Ifma521, 1, 22, 8, CHORDBY),
            _ if mulx && avx2 => (Kind::Avx2521, 1, 18, 4, STEP),
            _ if mulx => (Kind::Mulx521, 12, 18, 4, STEP),
            _ if a64 && sve2 => (Kind::Sve521, 9, 18, 8, MINUS),
            _ if a64 => (Kind::Neon521, 9, 18, 8, MINUS),
            _ => (Kind::P521, 9, 18, 4, TWICE),
        };
        let passes = (129 * bits - 110).div_ceil(56).div_ceil(60); // c/curve.c
        Field {
            kind,
            unit,
            entry,
            least,
            last,
            bits,
            limbs: (bits + 6) / 60 + 1,
            passes,
            set: choose_set(kind, cpu.0),
        }
    }

    /// Returns the routine for BASE or TIMES.
    pub fn routine(&self, code: Code) -> Routine {
        SETS[self.set][self.bits / 521][(code - BASE) as usize]
    }

    pub fn has(&self, code: Code) -> bool {
        self.routine(code).number != 0
    }

    /// Returns by if there is a routine for code, else plain.
    pub fn either(&self, code: Code, by: usize, plain: usize) -> usize {
        if self.has(code) { by } else { plain }
    }

    /// Programs depend on the field alone: on whether it can have routines, and on whether they divide. BASE then gives HOM.
    pub fn routed(&self) -> bool {
        !matches!(
            self.kind,
            Kind::P384 | Kind::P521 | Kind::Narrow384 | Kind::Narrow521
        )
    }

    /// Says whether BASE serves verification too. On P-521 with IFMA the two routines in a row lower the clock.
    pub fn sums(&self) -> bool {
        !matches!(self.kind, Kind::Ifma521) && self.has(BASE)
    }

    /// Says whether verification multiplies on Open384.
    pub fn opens(&self) -> bool {
        SETS[self.set][self.bits / 521][4].number != 0
    }

    pub fn divides(&self) -> bool {
        matches!(self.kind, Kind::Ifma384 | Kind::Ifma521)
    }

    /// Returns the word CHOICE. Below the stack of a routine the frame of a signal has room.
    pub const fn choice(&self) -> u64 {
        let (r, mut word, mut i) = (
            SETS[self.set][self.bits / 521],
            (AHEAD[self.set][self.bits / 521] as u64) << 56,
            0,
        );
        while i < 5 {
            word |= (r[i].number as u64) << (8 * (i + 2));
            if i < 2 && r[i].number != 0 {
                word |= ((r[i].stack + 64 + 16384).div_ceil(4096) as u64) << (8 * i);
            }
            i += 1;
        }
        word
    }

    /// Returns the text that BASE loads, in the place of tables.
    pub fn text(&self) -> &[u64] {
        crate::fastp::arch::text(&self.bits, 128 * AHEAD[self.set][self.bits / 521])
    }

    // The guards let the compiler drop the layouts of other processors.
    /// For the instructions between STEP and PLUS, of which a machine with PLUS has none.
    pub fn knows(&self, code: Code) -> bool {
        code <= self.last && self.last < PLUS
    }

    pub fn table(
        &self,
        m: &Memory,
        x: Run,
        n: Run,
        t: &mut [u64],
        first: usize,
        size: usize,
        secret: bool,
    ) {
        match self.kind {
            Kind::Mulx384 if ASSEMBLY & Cpu::MULX != 0 => {
                mulx::table384(m, x, n, t, first, size, secret)
            }
            Kind::P384 | Kind::Mulx384 => words::table::<P384, 6>(m, x, n, t, first, size, secret),
            Kind::Words384 if ASSEMBLY & Cpu::A64 != 0 => {
                neon::table::<6>(m, x, n, t, first, size, secret)
            }
            Kind::P521 => words::table::<P521, 9>(m, x, n, t, first, size, secret),
            Kind::Mulx521 if ASSEMBLY & Cpu::MULX != 0 => {
                mulx::table(m, x, n, t, first, size, secret)
            }
            Kind::Avx2384 if ASSEMBLY & Cpu::AVX2 != 0 => {
                avx2::table::<8>(m, x, n, t, first, secret)
            }
            Kind::Avx2521 if ASSEMBLY & Cpu::AVX2 != 0 => {
                avx2::table::<9>(m, x, n, t, first, secret)
            }
            Kind::Ifma384 | Kind::Narrow384 if ASSEMBLY & Cpu::IFMA != 0 => {
                ifma::table::<8>(m, x, n, t, first, secret)
            }
            Kind::Ifma521 | Kind::Narrow521 if ASSEMBLY & Cpu::IFMA != 0 => {
                ifma::table::<11>(m, x, n, t, first, secret)
            }
            Kind::Neon384 if ASSEMBLY & Cpu::A64 != 0 => {
                neon::table::<8>(m, x, n, t, first, size, secret)
            }
            Kind::Neon521 if ASSEMBLY & Cpu::A64 != 0 => {
                neon::table::<9>(m, x, n, t, first, size, secret)
            }
            Kind::Sve384 if ASSEMBLY & Cpu::SVE2 != 0 => {
                neon::table::<8>(m, x, n, t, first, size, secret)
            }
            Kind::Sve521 if ASSEMBLY & Cpu::SVE2 != 0 => {
                neon::table::<9>(m, x, n, t, first, size, secret)
            }
            _ => unreachable!(),
        }
    }

    pub fn pick(&self, m: &mut Memory, x: Run, n: Run, t: &[u64], size: usize, digit: usize) {
        match self.kind {
            Kind::P384 | Kind::Mulx384 | Kind::Words384 => {
                words::pick::<P384, 6>(m, x, n, t, size, digit)
            }
            Kind::P521 => words::pick::<P521, 9>(m, x, n, t, size, digit),
            Kind::Mulx521 if ASSEMBLY & Cpu::MULX != 0 => mulx::pick(m, x, n, t, size, digit),
            Kind::Avx2384 if ASSEMBLY & Cpu::AVX2 != 0 => avx2::pick::<8>(m, x, n, t, size, digit),
            Kind::Avx2521 if ASSEMBLY & Cpu::AVX2 != 0 => avx2::pick::<9>(m, x, n, t, size, digit),
            Kind::Ifma384 | Kind::Narrow384 if ASSEMBLY & Cpu::IFMA != 0 => {
                ifma::pick::<8>(m, x, n, t, size, digit)
            }
            Kind::Ifma521 | Kind::Narrow521 if ASSEMBLY & Cpu::IFMA != 0 => {
                ifma::pick::<11>(m, x, n, t, size, digit)
            }
            Kind::Neon384 if ASSEMBLY & Cpu::A64 != 0 => {
                words::pick::<Singles, 8>(m, x, n, t, size, digit)
            }
            Kind::Neon521 if ASSEMBLY & Cpu::A64 != 0 => {
                words::pick::<Pairs, 9>(m, x, n, t, size, digit)
            }
            Kind::Sve384 if ASSEMBLY & Cpu::SVE2 != 0 => {
                words::pick::<Singles, 8>(m, x, n, t, size, digit)
            }
            Kind::Sve521 if ASSEMBLY & Cpu::SVE2 != 0 => {
                words::pick::<Singles, 9>(m, x, n, t, size, digit)
            }
            _ => unreachable!(),
        }
    }
}
