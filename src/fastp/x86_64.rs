//! Barriers, clearing, detection and the assembly on x86-64.
#![allow(unused_unsafe)] // later compilers know some of these as safe
use crate::fastp::Cpu;
pub use crate::fastp::other::clear_x18;
use core::arch::{asm, x86_64::*};

/// Keeps the compiler from seeing that x is a mask (chapter 13).
#[inline(always)]
pub fn opaque(mut x: u64) -> u64 {
    // SAFETY: no instruction.
    unsafe { asm!("/* {0} */", inout(reg) x, options(pure, nomem, nostack, preserves_flags)) };
    x
}

/// The compiler has to assume that all of x is read and written here.
#[inline(always)]
pub fn escape<T>(x: &mut [T]) {
    // SAFETY: no instruction.
    unsafe { asm!("/* {0} */", in(reg) x.as_mut_ptr(), options(nostack, preserves_flags)) }
}

pub fn prefetch_line(x: &u64) {
    // SAFETY: a hint.
    unsafe { asm!("prefetcht0 [{0}]", in(reg) x, options(readonly, nostack, preserves_flags)) }
}

/// Adds with the carry c. From these forms the compiler makes chains, which take a sixth off P-384.
#[inline(always)]
pub fn adc(x: u64, y: u64, c: &mut u64) -> u64 {
    let mut r = 0;
    // SAFETY: in all of x86-64.
    *c = unsafe { _addcarry_u64(*c as u8, x, y, &mut r) } as u64;
    r
}

#[inline(always)]
pub fn sbb(x: u64, y: u64, c: &mut u64) -> u64 {
    let mut r = 0;
    // SAFETY: in all of x86-64.
    *c = unsafe { _subborrow_u64(*c as u8, x, y, &mut r) } as u64;
    r
}

/// Registers 16 to 31 are cleared where detect finds them, since the C library's memcpy uses them. The upper halves of 0 to 15
/// are cleared in builds with AVX; in others only the C library writes them, and is trusted to end with vzeroupper.
#[inline(always)]
pub fn clear_registers(cpu: u64) {
    // SAFETY: writes registers that a call may change. cpu is the word CPU of a memory: the bits of a Cpu, or zero after
    // clearing, so AVX512 comes from detect.
    unsafe {
        asm!(
            "test edi, edi; jz 2f; xor edi, edi",
            ".irp r,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31; vmovd xmm\\r, edi; .endr",
            ".irp r,0,1,2,3,4,5,6,7; kxorw k\\r, k\\r, k\\r; .endr",
            "2:",
            ".irp r,eax,ecx,edx,esi,r8d,r9d,r10d,r11d; xor \\r, \\r; .endr",
            ".if {sse}",
            ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15; pxor xmm\\r, xmm\\r; .endr",
            ".endif",
            ".if {avx}; vzeroall; .endif",
            sse = const cfg!(target_feature = "sse2") as u8,
            avx = const cfg!(target_feature = "avx") as u8,
            inout("edi") cpu as u32 & Cpu::AVX512 => _,
            clobber_abi("sysv64"),
            options(nomem, nostack)
        )
    }
}

/// Fills the queue of stores with zeros. On Zen 3 and 4 a load can take a stale word from it, such as the caller's copy
/// of a key, and compiled code may use what it loads as an address.
#[inline(always)]
pub fn drain() {
    // SAFETY: without the option nostack the word below the stack pointer is free.
    unsafe {
        asm!(
            ".rept 64; mov qword ptr [rsp - 8], 0; .endr",
            options(preserves_flags)
        )
    }
}

pub fn enter(_: u64) -> u64 {
    1
}

pub fn leave(_: u64) {}

/// As c/cpu.c, but with AVX512, also in builds without assembly. Preferences may be set without MULX, and do nothing.
pub fn detect() -> u32 {
    let has = |word: u64, bits: &[u32]| bits.iter().fold(true, |all, b| all & (word >> b & 1 == 1));
    if cfg!(any(target_env = "sgx", target_os = "netbsd")) {
        return 0; // cpuid faults in SGX; for NetBSD see c/cpu.c
    }
    // SAFETY: in all of x86-64.
    let (vendor, model) = unsafe { (__cpuid(0), __cpuid(1)) };
    if vendor.eax < 7 || !has(model.ecx as u64, &[27, 28]) {
        return 0; // no OSXSAVE or no AVX
    }
    // SAFETY: leaf 7 exists, and OSXSAVE allows xgetbv.
    let (leaf, xcr0) = unsafe { (__cpuid_count(7, 0), _xgetbv(0)) };
    let b = leaf.ebx as u64;
    let mulx = has(xcr0, &[1, 2]) & has(b, &[3, 5, 8, 19]); // the system saves xmm and ymm; BMI1, AVX2, BMI2, ADX
    let avx512 = cfg!(target_feature = "sse2") & has(xcr0, &[1, 2, 5, 6, 7]) & has(b, &[16]); // and k and zmm; AVX-512 F
    let ifma = mulx & avx512 & has(b, &[17, 21, 30, 31]) & has(leaf.ecx as u64, &[6]); // DQ, IFMA, BW, VL; VBMI2
    let ifma = ifma & !cfg!(target_vendor = "apple"); // see c/cpu.c
    let amd = vendor.ebx == u32::from_le_bytes(*b"Auth");
    let (fma, zen2) = (model.ecx >> 12 & 1 == 1, amd & (model.eax >> 16 >= 0x83)); // Zen 2 and up
    let fma = fma & !(cfg!(target_os = "openbsd") & ifma); // see c/cpu.c
    let all = [
        (mulx, Cpu::MULX),
        (ifma, Cpu::IFMA),
        (fma & (ifma | zen2 | (model.eax >> 4 == 0x5065)), Cpu::TUNED), // also Skylake and Cascade Lake servers
        (zen2 & (model.eax >> 20 == 8), Cpu::PAIRS),                    // Zen 2
        (avx512, Cpu::AVX512),
        (!amd & ifma & (model.eax >> 4 != 0x606a), Cpu::SPACED), // not on Ice Lake
        (amd, Cpu::AVX2),
        (amd & (model.eax >> 20 >= 11), Cpu::WIDE), // Zen 5
        (model.eax >> 4 == 0x806f, Cpu::PACED),     // Sapphire Rapids
        (model.eax >> 4 == 0xc06f, Cpu::MIXED),     // Emerald Rapids
        (model.eax >> 4 == 0xa06d, Cpu::SHORT),     // Granite Rapids
    ];
    all.iter().map(|&(on, bit)| on as u32 * bit).sum()
}

#[cfg(not(all(
    feature = "asm",
    unix,
    not(target_os = "cygwin"),
    target_pointer_width = "64",
    target_feature = "sse2"
)))]
pub use crate::fastp::other::{ASSEMBLY, machine, text};
#[cfg(all(
    feature = "asm",
    unix,
    not(target_os = "cygwin"),
    target_pointer_width = "64",
    target_feature = "sse2"
))]
pub use assembly::{ASSEMBLY, machine, text};

#[cfg(all(
    feature = "asm",
    unix,
    not(target_os = "cygwin"),
    target_pointer_width = "64",
    target_feature = "sse2"
))]
mod assembly {
    use crate::fastp::{Cpu, field::Kind, machine::Memory, system::machines};
    machines!(["asm/machine_x86_64.S"], (att_syntax, raw),
        Mulx384 mulx384 Mulx521 mulx521 Avx2384 avx2384 Avx2521 avx2521 Ifma384 ifma384 Ifma521 ifma521
        Narrow384 ifma128384 Narrow521 ifma128521 Open384 open384);
    pub const ASSEMBLY: u32 = Cpu::IFMA | Cpu::MULX | Cpu::AVX2;
}
