//! Draft 5. Full-width draws, 256-bit challenges and 131-byte final signatures.

const VERSION: u8 = 5;
/// A final Schnorr signature in this draft's wire format.
pub type Signature = [u8; 131];

use crate::wire::{pack, restore};

// Compile the same protocol with distinct key, roster and session types.
#[path = "protocol.rs"]
pub(crate) mod protocol;
pub use protocol::{PublicKey, SigningKey, Verifier, adaptor, batch, hd, musig2};
