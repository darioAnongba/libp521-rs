//! What is unsafe and common to all processors. x86_64.rs, aarch64.rs and other.rs have the rest.
use crate::fastp::arch::{clear_x18, escape, machine, prefetch_line};
use crate::fastp::field::{Field, Kind};
use crate::fastp::{Error, machine::Memory, words};

#[inline(always)] // a call of memset would be a jump by address with a key as first argument
pub fn wipe<T: Copy + Default>(x: &mut [T]) {
    x.fill(T::default());
    escape(x);
}

/// What compiled code leaves behind is cleared by a best effort (chapter 13): first the
/// registers, then these 16 KiB, which hold the frames of steps and of a signal below them.
#[inline(never)]
pub fn burn() {
    wipe(&mut [0u64; 2048]);
}

/// Returns the number of words up to the next cache line.
pub fn to_line(words: &[u64]) -> usize {
    (words.as_ptr() as usize / 8).wrapping_neg() % 8
}

/// words is not empty.
#[inline(always)]
pub fn prefetch(words: &[u64]) {
    for i in 0..words.len().div_ceil(8) {
        prefetch_line(&words[8 * i]);
    }
    prefetch_line(&words[words.len() - 1]);
}

impl Field {
    /// The one call of a machine, for comb.rs and curve.rs, which pass only their own programs. A machine takes a
    /// program, memory, tables, two inputs and an output, and says whether the program passed its checks. Inlined: as a
    /// call it reloads the address of the inputs from the stack, and Zen 4 can hand such a load a stale word.
    #[inline(always)]
    pub fn run(
        &self,
        program: &[u64],
        m: &mut Memory,
        tables: &[u64],
        input: (&[u8], &[u8]),
        out: &mut [u8],
    ) -> bool {
        // What the assembly assumes, and where it comes from:
        // - Instructions: choose gives a field only for a Cpu with IFMA, MULX, A64 or SVE2. Only detect and from_bits set
        //   these; detect sets IFMA only where MULX holds, and MULX includes AVX2. Preferences choose among such fields.
        // - Calls: the C convention of the targets with ASSEMBLY. Registers of the caller, MXCSR and DIT are
        //   restored, x18 is not touched. It calls only its own routines, never unwinds, and keeps no pointer and no state of its own.
        // - Stack: under 17 KiB, written only at or above a stack pointer that moves down in steps below a page. With
        //   TUNED up to 56 KiB: each page of a routine's frames is touched in turn before the routine runs.
        // - Reads: the program up to its END; the n bytes of each LOAD, from byte b on; for each SCAN its table, whole; the
        //   constants of the routines; for BASE the text that Field::text gives; m. Writes: m and the n bytes of each STORE.
        //   No address depends on data, but Open384's masked digits, so any contents are safe. The programs depend on no
        //   key, point or signature, equal those of the C (tests.rs), and are followed there through all their
        //   operands (tests/program_test.c). curve.rs passes inputs and outputs of L or 2L bytes by their types, a digest
        //   of n or more, and tables whose length it checks. It opens the Program in Work before each use, and writes two
        //   programs by hand: a LOAD for the digest, and END 1. public.rs passes eight times as many bytes by its types
        //   too (tests/public_test.c follows its programs), and digests whose length it has divided by eight.
        // - Borrows: it writes only through the two &mut, which overlap nothing else, so threads can share the rest.
        // - All these words are initialised, and eight bytes of alignment are enough.
        match self.kind {
            Kind::P384 => words::run384(program, m, tables, input, out),
            Kind::P521 => words::run521(program, m, tables, input, out),
            kind => {
                clear_x18();
                // SAFETY: the list above.
                unsafe { machine(kind, program, m, tables, input, out) }
            }
        }
    }
}

/// Includes files of assembly, and declares its machines, under names with the crate's version.
/// The assembler reads #include and #if as comments: this stands in for asm/abi.h, and the cfg of the caller for the
/// conditions.
#[allow(unused)]
macro_rules! machines {
    ($files:tt, $options:tt, $($kind:ident $name:ident)*) => {
        #[cfg(target_vendor = "apple")]
        machines!(@ "asm/macho.inc", $files, $options);
        #[cfg(not(target_vendor = "apple"))]
        machines!(@ "asm/elf.inc", $files, $options);
        /// Safety: see Field::run.
        #[inline(always)]
        pub unsafe fn machine(kind: Kind, p: &[u64], m: &mut Memory, t: &[u64], input: (&[u8], &[u8]), out: &mut [u8]) -> bool {
            unsafe extern "C" {
                $(#[link_name = concat!(machines!(@prefix), "fastp_run_", stringify!($name))]
                fn $name(p: *const u64, m: *mut Memory, t: *const u64, a: *const u8, b: *const u8, out: *mut u8) -> i32;)*
            }
            #[inline(never)] // the symbols are hidden: other crates must not name them
            fn address(kind: Kind) -> unsafe extern "C" fn(*const u64, *mut Memory, *const u64, *const u8, *const u8, *mut u8) -> i32 {
                match kind {
                    $(Kind::$kind => $name,)*
                    _ => unreachable!(),
                }
            }
            // SAFETY: the caller's.
            unsafe { address(kind)(p.as_ptr(), m, t.as_ptr(), input.0.as_ptr(), input.1.as_ptr(), out.as_mut_ptr()) == 0 }
        }
        /// Returns so many words of the text of the routine for BASE, which has them (tests/routine_test.c).
        #[inline(never)]
        pub fn text(bits: &usize, words: usize) -> &[u64] {
            unsafe extern "C" {
                #[link_name = concat!(machines!(@prefix), "fastp_text384")]
                static TEXT384: u64;
                #[link_name = concat!(machines!(@prefix), "fastp_text521")]
                static TEXT521: u64;
            }
            let at = if *bits == 384 { &raw const TEXT384 } else { &raw const TEXT521 };
            // SAFETY: the text is aligned, readable and never written.
            unsafe { core::slice::from_raw_parts(at, words) }
        }
    };
    (@ $format:literal, [$($file:literal)*], $options:tt) => {
        core::arch::global_asm!(
            include_str!($format),
            concat!(".macro function name\n symbol ", machines!(@prefix), "\\name\n.endm"),
            concat!(".macro endfunction name\n endsymbol ", machines!(@prefix), "\\name\n.endm"),
            concat!(".macro text name\n place ", machines!(@prefix), "\\name\n.endm"),
            $(include_str!($file),)*
            ".text",
            ".irp name,function,endfunction,symbol,endsymbol,rodata,late,gap,address,text,place\n.purgem \\name\n.endr",
            options $options
        );
    };
    (@prefix) => {
        concat!("rust_", env!("CARGO_PKG_VERSION_MAJOR"), "_", env!("CARGO_PKG_VERSION_MINOR"), "_", env!("CARGO_PKG_VERSION_PATCH"), "_")
    };
}
#[allow(unused)]
pub(crate) use machines;

/// Bytes that are overwritten when dropped. A move leaves the old place as it was, so fill them where they stay.
#[repr(transparent)]
pub struct Secret<const L: usize>(pub [u8; L]);

impl<const L: usize> Secret<L> {
    /// Returns zeros.
    pub const fn zero() -> Self {
        Secret([0; L])
    }
}

impl<const L: usize> Drop for Secret<L> {
    fn drop(&mut self) {
        wipe(&mut self.0)
    }
}

/// Allows or disables speculative store bypass for the calling thread, and fails where the system does not let it (all
/// but Linux and Android). No other call touches the setting. Disable it on Granite and Emerald Rapids, best at the start
/// of the process: threads and programs that it starts inherit the setting.
pub fn store_bypass(allowed: bool) -> Result<(), Error> {
    #[cfg(all(not(miri), any(target_os = "linux", target_os = "android")))]
    {
        unsafe extern "C" {
            fn prctl(option: core::ffi::c_int, ...) -> core::ffi::c_int;
        }
        let [bypass, value, unused]: [core::ffi::c_ulong; 3] = [0, if allowed { 2 } else { 4 }, 0];
        // SAFETY: PR_SET_SPECULATION_CTRL takes four numbers, as in c/cpu.c, and touches no memory of ours.
        if unsafe { prctl(53, bypass, value, unused, unused) } == 0 {
            return Ok(());
        }
    }
    let _ = allowed;
    Err(Error)
}

/// What the processor offers: features, and preferences among them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cpu(pub(crate) u32);

impl Cpu {
    /// x86-64: AVX-512 F, DQ, BW, VL, IFMA and VBMI2 (and so PREFETCHW).
    pub const IFMA: u32 = 1;
    /// x86-64: BMI1, BMI2, ADX and AVX2.
    pub const MULX: u32 = 2;
    /// AArch64 assembly.
    pub const A64: u32 = 4;
    /// AArch64: PSTATE.DIT is set while keys and nonces are worked on, in the portable code too.
    pub const DIT: u32 = 8;
    /// AArch64: the barrier behind that write is sb.
    pub const SB: u32 = 16;
    /// AArch64: SVE2.
    pub const SVE2: u32 = 2048;
    /// x86-64: AVX-512 F, whose registers the portable code clears.
    pub const AVX512: u32 = 4096;
    /// A preference: products in AVX2, and with IFMA two inversions in 512 bits, as on AMD's cores.
    pub const AVX2: u32 = 32;
    /// A preference: IFMA products are spaced out, for Sapphire Rapids; not on kept tables of P-384.
    pub const PACED: u32 = 64;
    /// A preference: IFMA units in 512 bits, for Zen 5. On Apple's cores from M4 on, more routines.
    pub const WIDE: u32 = 128;
    /// A preference: products of words on AArch64, for all cores but the narrowest, and for P-384 on Zen 2.
    pub const PAIRS: u32 = 256;
    /// A preference: PACED for doublings only, for Intel's cores with IFMA but Ice Lake. It bars the routines without IFMA.
    pub const SPACED: u32 = 512;
    /// A preference: WIDE in calls on kept tables of P-521, and PACED under a prepared key, for Granite Rapids.
    pub const SHORT: u32 = 1024;
    /// A preference: in calls on kept tables WIDE on P-384, and PACED on P-521 (the routines too) and under a prepared
    /// key, for Emerald Rapids.
    pub const MIXED: u32 = 8192;
    /// A preference that is never detected: IFMA on 128 bits, for calls that are rare on Ice Lake.
    pub const NARROW: u32 = 16384;
    /// Whole multiplications run as routines, for the core that the other bits describe. On x86-64 it needs FMA.
    pub const TUNED: u32 = 65536;
    /// AArch64: the routines for Neoverse V1 and V2. With SVE2, calling threads keep vectors of 128 bits.
    pub const LANES: u32 = 262144;

    /// Asks the processor, on x86-64 (but for NetBSD and SGX) and on AArch64 under Linux, Android and Apple's systems.
    /// Elsewhere it finds nothing: the portable code runs, on AArch64 without DIT. It finds less under macOS and OpenBSD.
    pub fn detect() -> Cpu {
        Cpu(crate::fastp::arch::detect())
    }

    /// For a caller who knows better than detect. What DIT and AVX512 protect is protected only if their bits are set.
    ///
    /// # Safety
    ///
    /// The processor and the system support each feature whose bit is set, and MULX if IFMA is set. With LANES and SVE2,
    /// the threads that call keep vectors of 128 bits. With TUNED, code can be read.
    pub const unsafe fn from_bits(bits: u32) -> Cpu {
        Cpu(bits)
    }

    /// Returns the bits.
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Keeps the features whose bits are set in mask, and DIT, SB, AVX512 and SPACED, which protect secrets. 0 gives the
    /// portable code. On Apple's cores a mask with A64 needs PAIRS too (README).
    pub fn only(self, mask: u32) -> Cpu {
        Cpu(self.0 & (mask | Cpu::DIT | Cpu::SB | Cpu::AVX512 | Cpu::SPACED))
    }

    /// Adds the preferences among bits (with A64, PAIRS alone) and ignores the rest. They take effect only with the features that they need.
    pub fn prefer(self, bits: u32) -> Cpu {
        let x86 = Cpu::AVX2
            | Cpu::PACED
            | Cpu::WIDE
            | Cpu::SPACED
            | Cpu::SHORT
            | Cpu::MIXED
            | Cpu::NARROW;
        Cpu(self.0 | bits & (if self.0 & Cpu::A64 == 0 { x86 } else { 0 } | Cpu::PAIRS))
    }
}
