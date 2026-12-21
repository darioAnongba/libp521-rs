//! Experimental P-521 wallet primitives for synthetic keys only.
//! Choose [v4], [v5] or [v6] explicitly. The root API stays on draft 4.
//! Never infer a draft from a public key or try another after failure.
//!
//! Key types from different drafts cannot share a roster.
//! ```compile_fail
//! use p521_bitcoin::{v5, v6};
//! fn mixed(a: v5::PublicKey, b: v6::PublicKey) {
//!     let _ = v5::musig2::Roster::new(&[a, b]);
//! }
//! ```
#![cfg_attr(doctest, doc = include_str!("../README.md"))]
#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![expect(
    clippy::duplicate_mod,
    reason = "each draft compiles the shared protocol with distinct key and session types"
)]

pub mod compact;
pub mod v4;
pub mod v5;
pub mod v6;
mod wire;

use p521::elliptic_curve::Group;
use p521::{
    ProjectivePoint as Point, Scalar,
    elliptic_curve::subtle::{Choice, ConstantTimeEq},
};
pub use v4::{PublicKey, SigningKey, Verifier, adaptor, batch, hd, musig2};

/// Failure to parse, derive, sign or verify.
#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    /// Noncanonical scalar or a forbidden zero.
    Scalar,
    /// Invalid packed point or infinity.
    Point,
    /// Invalid seed length.
    Seed,
    /// Wrong envelope magic, profile, key kind or root metadata.
    Envelope,
    /// A child at depth 256 cannot be encoded.
    Depth,
    /// Hardened derivation requires a private key.
    Hardened,
    /// Inconsistent participants, nonces or shares.
    Session,
    /// Operating system entropy unavailable.
    Random,
    /// Signature equation failed.
    Verification,
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "P-521 error: {self:?}")
    }
}
impl std::error::Error for Error {}
type Result<T> = core::result::Result<T, Error>;

// Only the final validity bit may affect control flow on secret paths.
fn accepted(choice: Choice) -> bool {
    #[cfg(p521_ct)]
    let choice = ct_probe::public(choice);
    bool::from(choice)
}

// Route fixed-base products, including secret nonces and unreleased
// responses, through RustCrypto's full-scan generator table.
fn generator_mul(s: &Scalar) -> Point {
    Point::mul_by_generator(s)
}

fn equation(lhs: Point, rhs: Point) -> Result<()> {
    if accepted(lhs.ct_eq(&rhs)) {
        Ok(())
    } else {
        Err(Error::Verification)
    }
}

#[test]
fn generator_table_matches_variable_base() {
    for row in include_str!("../tests/vectors/wire.txt").lines() {
        let bytes = hex::decode(row.split_whitespace().next().unwrap()).unwrap();
        let s = v4::protocol::transcript::reduce(&bytes.try_into().unwrap());
        assert_eq!(generator_mul(&s), Point::GENERATOR * s);
    }
    // Large runs of carries, alternating signs and every individual bit.
    for b in [0x07, 0x08, 0x78, 0x87, 0x88, 0xff] {
        let s = v4::protocol::transcript::reduce(&[b; 66]);
        assert_eq!(generator_mul(&s), Point::GENERATOR * s);
    }
    let mut s = Scalar::ONE;
    let mut p = Point::GENERATOR;
    for _ in 0..521 {
        assert_eq!(generator_mul(&s), p);
        s += s;
        p = p.double();
    }
}

#[cfg(all(kani, test))]
#[path = "../verify/scalar.rs"]
mod scalar_proofs;
