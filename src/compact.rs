//! Experimental 131-byte transport for ordinary, completed signatures.
//!
//! This layout is local to this crate. Agree on it explicitly with the
//! peer. It saves one byte by moving response bit 520 to bit 1 of the
//! packed R header. Bits 2 through 6 remain zero. The challenge still
//! commits to the original packed R with all six reserved bits clear.
//! Always restore the draft 4 signature before verification.
use crate::{Error, Result, parse_signature, wire};

/// A structurally valid transport encoding. Parsing alone does not verify it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CompactSignature([u8; 131]);

impl CompactSignature {
    /// Check the canonical packed point and scalar before compacting.
    pub fn from_signature(signature: &[u8; 132]) -> Result<Self> {
        parse_signature(signature)?;
        Ok(Self(
            wire::squeeze(signature).expect("validated signature headers"),
        ))
    }

    /// Reject nonzero reserved bits, invalid points and out-of-range scalars.
    pub fn from_bytes(raw: &[u8; 131]) -> Result<Self> {
        let signature = wire::restore(raw).ok_or(Error::Point)?;
        parse_signature(&signature)?;
        Ok(Self(*raw))
    }

    /// Return the explicitly negotiated transport bytes.
    pub fn to_bytes(self) -> [u8; 131] {
        self.0
    }

    /// Restore the exact 132 bytes consumed by [crate::PublicKey::verify].
    pub fn to_signature(self) -> [u8; 132] {
        wire::restore(&self.0).expect("validated compact header")
    }
}
