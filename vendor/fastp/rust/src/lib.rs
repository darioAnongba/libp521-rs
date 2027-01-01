//! ECDH and ECDSA on P-384 and P-521, by the formulas of note 000002. The files follow those of `c/`, and the assembly is
//! the same.
//!
//! Integers are big-endian in L = 48 or 66 bytes. Private keys d and nonces k are secret and have to lie in [1, n − 1].
//! To draw one, fill it with random bytes, on P-521 clear all but the lowest bit of the first byte, and give up if the
//! call fails: the draw is to blame less than once in 2^190. Points and signatures are public: time depends on them. So
//! is the length of a digest, on P-521 a digest of over 65 bytes, and every digest in verification. A call takes under
//! 21 KiB of stack (check_claims 26; 56 with Cpu::TUNED; Curve::new 40 unoptimised), and counts on the compiler's probes, which x86-64
//! and AArch64 have. Clearing, branches and addresses are tested on these two (make check-rust-steps), in release builds.
//!
//! Unoptimised builds leave secrets on the stack, and overflow checks branch on them: set opt-level = 3 and
//! overflow-checks = false under [profile.dev.package.fastp] too. The methods of Curve are generic and take the opt-level
//! of the crate that calls them: optimise that too.
//!
//! The feature asm (on by default) brings the assembly. Two versions of the crate do not link under fat LTO with it.
//! Builds for AArch64 that reserve x18 by an option (-Zfixed-x18, shadow call stacks) set the feature fixed-x18.
//!
//! [Curve::with] takes other methods and layouts, for comparison, and [Extra] holds the programs of further calls (README).
//!
//! ```
//! use fastp::*;
//! # fn random(x: &mut [u8]) { static N: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1); x.fill(N.fetch_add(2, std::sync::atomic::Ordering::Relaxed)) }
//! fn draw(x: &mut Secret<66>) {
//!     random(&mut x.0); // from the system's generator
//!     x.0[0] &= 1;
//! }
//! let w = &mut Box::new(Work::new());
//! let curve = P521::new(vec![0; CURVE_WORDS].leak(), w, Cpu::detect())?;
//! let (mut d, mut k, mut shared) = (Secret::zero(), Secret::zero(), Secret::zero());
//! draw(&mut d);
//! let point = curve.public_key(w, &d)?;
//! draw(&mut k); // anew for each signature
//! let signature = curve.sign(w, &d, &k, &[7; 64])?; // a digest of SHA-512
//! curve.verify(w, &point, &[7; 64], &signature)?;
//! draw(&mut k); // an ephemeral key
//! let mut seed = Seed::zero();
//! random(&mut seed.0);
//! curve.ecdh(w, &mut shared, &k, &point, &seed)?;
//! # Ok::<(), Error>(())
//! ```
//!
//! No call clears an alternate signal stack (README). A program whose handlers run on one blocks signals meanwhile,
//! here by the crate libc:
//!
//! ```text
//! let (mut all, mut old) = unsafe { core::mem::zeroed() };
//! unsafe { libc::sigfillset(&mut all) };
//! unsafe { libc::pthread_sigmask(libc::SIG_BLOCK, &all, &mut old) };
//! let signature = curve.sign(w, &d, &k, &[7; 64]); // no ? before the mask is back
//! unsafe { libc::pthread_sigmask(libc::SIG_SETMASK, &old, core::ptr::null_mut()) };
//! ```
#![no_std]
#![deny(unsafe_code)]
#![warn(missing_docs, unsafe_op_in_unsafe_fn, clippy::undocumented_unsafe_blocks)]
#![allow(clippy::needless_range_loop, clippy::too_many_arguments)] // for Aeneas

mod chains;
mod comb;
mod curve;
mod field;
mod formulas;
mod layouts;
mod machine;
mod modulus;
mod other;
mod p384;
mod p521;
mod routines;
#[allow(unsafe_code)]
mod system;
mod windows;
mod words;

#[cfg(any(miri, not(any(target_arch = "x86_64", target_arch = "aarch64"))))]
use other as arch;
#[cfg(all(not(miri), any(target_arch = "x86_64", target_arch = "aarch64")))]
#[cfg_attr(target_arch = "x86_64", path = "x86_64.rs")]
#[cfg_attr(target_arch = "aarch64", path = "aarch64.rs")]
#[allow(unsafe_code)]
mod arch;

// The layouts of the fields in assembly.
mod avx2;
mod ifma;
mod mulx;
mod neon;

pub use curve::public::{Claim, Extra, Schnorr, Secrets, EXTRA_WORDS, ROOM_WORDS, SCHNORR_WORDS};
pub use curve::{Curve, Error, Key, Peer, Point, Seed, Signature, Work, CURVE_WORDS, KEY_WORDS, P384, P521, PEER_WORDS};
pub use curve::{COMB_EIGHT, COMB_FOURS, COMB_START, COMB_SUMS, COMB_TOP};
pub use system::{store_bypass, Cpu, Secret};
pub use windows::method;
