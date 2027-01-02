//! Extraction crate for `cargo-hax into lean`.
//!
//! Includes the exact production `scalar_bytes`, `sha256`, and `wire` modules
//! via `#[path = ...]` so Lean 4 proofs target the production Rust code with
//! zero duplicated source.

#![no_std]
#![deny(unsafe_code)]

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Point,
    Scalar,
    Signature,
    Verification,
}

pub type Result<T> = core::result::Result<T, Error>;

#[path = "../../../src/scalar_bytes.rs"]
pub mod scalar_bytes;
#[path = "../../../src/sha256.rs"]
pub mod sha256;
#[path = "../../../src/wire.rs"]
pub mod wire;
