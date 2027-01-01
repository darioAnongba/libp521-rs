//! Barriers, clearing, detection and the assembly on AArch64, as in x86_64.rs.
use crate::fastp::Cpu;
pub use crate::fastp::other::{adc, drain, sbb};
use core::arch::asm;

#[inline(always)]
pub fn opaque(mut x: u64) -> u64 {
    // SAFETY: no instruction.
    unsafe { asm!("/* {0} */", inout(reg) x, options(pure, nomem, nostack, preserves_flags)) };
    x
}

#[inline(always)]
pub fn escape<T>(x: &mut [T]) {
    // SAFETY: no instruction.
    unsafe { asm!("/* {0} */", in(reg) x.as_mut_ptr(), options(nostack, preserves_flags)) }
}

pub fn prefetch_line(x: &u64) {
    // SAFETY: a hint.
    unsafe { asm!("prfm pldl1keep, [{0}]", in(reg) x, options(readonly, nostack, preserves_flags)) }
}

#[inline(always)]
pub fn clear_registers(_: u64) {
    clear_x18();
    // SAFETY: writes registers that a call may change; d8 to d15 are among those that clobber_abi has the compiler save.
    unsafe {
        asm!(
            ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17",
            "mov x\\r, xzr",
            ".endr",
            ".if {neon}",
            ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
            "movi v\\r\\().16b, 0",
            ".endr",
            ".endif",
            "cmp xzr, xzr",
            neon = const cfg!(target_feature = "neon") as u8,
            clobber_abi("C"),
            options(nomem, nostack)
        );
    }
}

/// Compiled code may leave a word of a table or a seed in x18, which the assembly does not touch. A signal during END
/// would save it below the cleared stack, so each run begins with this. On other systems than these x18 is the
/// platform's, or may be. A build that reserves it sets the feature fixed-x18.
#[inline(always)]
pub fn clear_x18() {
    #[cfg(all(
        any(
            target_os = "linux",
            target_os = "freebsd",
            target_os = "netbsd",
            target_os = "openbsd",
            target_os = "none"
        ),
        not(any(target_env = "ohos", feature = "fixed-x18"))
    ))]
    // SAFETY: on these targets x18 is a temporary.
    unsafe {
        asm!("mov x18, xzr", out("x18") _, options(nostack, preserves_flags))
    };
}

/// Sets PSTATE.DIT until leave, with a barrier behind the write on every path (chapter 13). Returns what DIT was, or
/// 1, which it never reads as, if it is left alone.
#[inline(always)]
pub fn enter(cpu: u64) -> u64 {
    let mut was = 1u64;
    // SAFETY: cpu is the word CPU of a memory: the bits of a Cpu, or zero after clearing. s3_3_c4_c2_5 is DIT, and the
    // words are msr dit, #1 and sb, for assemblers that do not know them.
    unsafe {
        if cpu as u32 & Cpu::DIT != 0 {
            asm!("mrs {0}, s3_3_c4_c2_5", ".inst 0xd503415f", out(reg) was, options(nostack))
        }
        if cpu as u32 & Cpu::SB != 0 {
            asm!(".inst 0xd50330ff", options(nostack))
        } else {
            asm!("dsb nsh", "isb", options(nostack))
        }
    }
    was
}

#[inline(always)]
pub fn leave(was: u64) {
    if was != 1 {
        // SAFETY: enter has read DIT.
        unsafe { asm!("msr s3_3_c4_c2_5, {0}", in(reg) was, options(nostack)) }
    }
}

#[cfg(any(target_os = "linux", target_os = "android"))]
pub fn detect() -> u32 {
    unsafe extern "C" {
        fn getauxval(kind: core::ffi::c_ulong) -> core::ffi::c_ulong;
        fn prctl(option: core::ffi::c_int, ...) -> core::ffi::c_int;
    }
    // SAFETY: reads AT_HWCAP and AT_HWCAP2.
    let (hw, hw2) = unsafe { (getauxval(16) as u32, getauxval(26) as u32) };
    // c/cpu.c has the reasons.
    let (sve, dit, sb, sve2) = (hw >> 22 & 1, hw >> 24 & 1, hw >> 29 & 1, hw2 >> 1 & 1);
    let mut midr = 0u64;
    if hw >> 11 & 1 == 1 {
        // SAFETY: with HWCAP_CPUID the kernel answers this.
        unsafe {
            asm!("mrs {0}, midr_el1", out(reg) midr, options(nomem, nostack, preserves_flags))
        }
    }
    // SAFETY: PR_SVE_GET_VL only reads.
    let v2 = midr & 0xff00fff0 == 0x4100d4f0
        && unsafe { prctl(51, 0usize, 0usize, 0usize, 0usize) } & 65535 == 16;
    let lanes = v2 || midr & 0xff00fff0 == 0x4100d400;
    let tuned =
        (lanes || midr & 0xff00fff0 == 0x4100d8e0) as u32 * Cpu::TUNED + lanes as u32 * Cpu::LANES;
    Cpu::A64 + dit * (Cpu::DIT + Cpu::PAIRS) + sb * Cpu::SB + (sve & sve2) * Cpu::SVE2 + tuned
}

#[cfg(target_vendor = "apple")]
pub fn detect() -> u32 {
    unsafe extern "C" {
        fn sysctlbyname(
            name: *const core::ffi::c_char,
            old: *mut i32,
            size: *mut usize,
            new: *mut u8,
            size: usize,
        ) -> i32;
    }
    let has = |name: &core::ffi::CStr| {
        let (mut v, mut n) = (0, 4);
        // SAFETY: v has the n bytes.
        (unsafe { sysctlbyname(name.as_ptr(), &mut v, &mut n, core::ptr::null_mut(), 0) } == 0
            && v == 1) as u32
    };
    let dit = has(c"hw.optional.arm.FEAT_DIT");
    let wide = has(c"hw.optional.arm.FEAT_SME") * Cpu::WIDE; // from M4 on
    Cpu::A64
        + dit * (Cpu::DIT + Cpu::PAIRS + Cpu::TUNED)
        + wide
        + has(c"hw.optional.arm.FEAT_SB") * Cpu::SB
}

#[cfg(not(any(target_os = "linux", target_os = "android", target_vendor = "apple")))]
pub use crate::fastp::other::detect;

#[cfg(not(all(
    feature = "asm",
    unix,
    target_pointer_width = "64",
    target_endian = "little",
    target_feature = "neon"
)))]
pub use crate::fastp::other::{ASSEMBLY, machine, text};
#[cfg(all(
    feature = "asm",
    unix,
    target_pointer_width = "64",
    target_endian = "little",
    target_feature = "neon"
))]
pub use assembly::{ASSEMBLY, machine, text};

#[cfg(all(
    feature = "asm",
    unix,
    target_pointer_width = "64",
    target_endian = "little",
    target_feature = "neon"
))]
mod assembly {
    use crate::fastp::{Cpu, field::Kind, machine::Memory, system::machines};
    machines!(["asm/machine_aarch64.S"], (raw), Neon384 neon384 Neon521 neon521 Sve384 sve384 Sve521 sve521 Words384 words384);
    pub const ASSEMBLY: u32 = Cpu::A64 | Cpu::SVE2;
}
