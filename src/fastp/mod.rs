//! Inlined `fastp` P-521 arithmetic engine from Anthropic note `000002`
//! (`a9d52cd52f`, MIT license) with local `bip-schnorr-secp521r1` bridge
//! routines in `bridge.rs`. See `src/fastp/README.md` for provenance.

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
mod system;
mod windows;
mod words;

#[cfg(any(miri, not(any(target_arch = "x86_64", target_arch = "aarch64"))))]
use other as arch;
#[cfg(all(not(miri), any(target_arch = "x86_64", target_arch = "aarch64")))]
#[cfg_attr(target_arch = "x86_64", path = "x86_64.rs")]
#[cfg_attr(target_arch = "aarch64", path = "aarch64.rs")]
mod arch;

// Layouts of the fields in assembly.
mod avx2;
mod ifma;
mod mulx;
mod neon;

pub use curve::public::{Claim, EXTRA_WORDS, Extra, ROOM_WORDS, SCHNORR_WORDS, Schnorr};
pub use curve::{CURVE_WORDS, Error, KEY_WORDS, Key, P521, Point, Work};
pub use system::{Cpu, Secret};
