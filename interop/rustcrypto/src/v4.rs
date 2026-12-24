//! Draft 4. Full-width draws and 132-byte final signatures.

const VERSION: u8 = 4;
/// A final Schnorr signature in this draft's wire format.
pub type Signature = [u8; 132];

fn pack(full: &[u8; 132]) -> Signature {
    *full
}

fn restore(raw: &Signature) -> Option<[u8; 132]> {
    Some(*raw)
}

// Compile the same protocol with distinct key, roster and session types.
#[path = "protocol.rs"]
pub(crate) mod protocol;
pub use protocol::{PublicKey, SigningKey, Verifier, adaptor, batch, hd, musig2};
