//! What stands in for x86_64.rs and aarch64.rs elsewhere and under Miri. These two reuse some of it. Elsewhere
//! black_box is a hint, registers are not cleared, nothing was timed, and on RV32 carries of secrets branch.
#![allow(unused)]
use crate::fastp::{field::Kind, machine::Memory};

pub fn opaque(x: u64) -> u64 {
    core::hint::black_box(x)
}

pub fn escape<T>(x: &mut [T]) {
    core::hint::black_box(x);
}

pub fn prefetch_line(_: &u64) {}

/// Adds with the carry c.
#[inline(always)]
pub fn adc(x: u64, y: u64, c: &mut u64) -> u64 {
    let t = x as u128 + y as u128 + *c as u128;
    *c = (t >> 64) as u64;
    t as u64
}

#[inline(always)]
pub fn sbb(x: u64, y: u64, c: &mut u64) -> u64 {
    let t = (x as u128).wrapping_sub(y as u128).wrapping_sub(*c as u128);
    *c = (t >> 64) as u64 & 1;
    t as u64
}

pub fn clear_registers(_: u64) {}

pub fn clear_x18() {}

pub fn drain() {}

pub fn enter(_: u64) -> u64 {
    1
}

pub fn leave(_: u64) {}

pub fn detect() -> u32 {
    0
}

/// The bits of Cpu for which there is assembly.
pub const ASSEMBLY: u32 = 0;

pub fn text(_: &usize, _: usize) -> &[u64] {
    &[]
}

/// Never called: choose gives no such kind.
#[allow(unsafe_code)]
pub unsafe fn machine(
    _: Kind,
    _: &[u64],
    _: &mut Memory,
    _: &[u64],
    _: (&[u8], &[u8]),
    _: &mut [u8],
) -> bool {
    unreachable!()
}
