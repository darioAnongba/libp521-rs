//! Zero-dependency FIPS 180-4 SHA-256, `xSHA256`, RFC 8439 ChaCha20, and
//! optional Keccak-based cXOF / framed SHAKE256 helpers.

use crate::backend::SecretBytes;
#[cfg(test)]
use crate::sha256::MIDSTATE_CHALLENGE;
#[cfg(feature = "adaptor")]
use crate::sha256::tagged_midstate;
use crate::sha256::{MIDSTATE_AUX, MIDSTATE_NONCE};
pub(crate) use crate::sha256::{Sha256, challenge};
use crate::{Error, Result};

/// Maximum message size accepted by `xSHA256` for single-signer nonce derivation
/// (`len(t || pk || m) < 2^32`, where `len(t || pk) == 132`).
pub(crate) const MAX_SIGN_MSG_LEN: u64 = (1u64 << 32) - 132;

/// Maximum message size accepted by `xSHA256` for adaptor nonce derivation
/// (`len(t || pk || T || m) < 2^32`, where `len(t || pk || T) == 198`).
#[cfg(feature = "adaptor")]
pub(crate) const MAX_ADAPTOR_MSG_LEN: u64 = (1u64 << 32) - 198;

#[cfg(feature = "adaptor")]
const MIDSTATE_ADAPTOR_NONCE: [u32; 8] = tagged_midstate(b"secp521r1-schnorr/adaptor/nonce");

/// Wipe SHA-256 state via `fastp::Secret` volatile zeroing on drop.
struct SecretSha256(Sha256);

impl SecretSha256 {
    fn from_midstate(state: [u32; 8]) -> Self {
        Self(Sha256::from_midstate(state))
    }

    fn update(&mut self, data: &[u8]) {
        self.0.update(data);
    }

    fn finalize_counter(&self, counter: u32) -> SecretBytes<32> {
        let mut h = SecretSha256(self.0.clone());
        h.0.update(&counter.to_be_bytes());
        let digest = h.0.clone().finalize();
        SecretBytes::new(digest)
    }
}

impl Drop for SecretSha256 {
    fn drop(&mut self) {
        // Move bytes through fastp::Secret so volatile zeroization clears them.
        let mut wipe_buf = SecretBytes::new(self.0.buf);
        self.0.buf = [0; 64];
        let mut wipe_state = SecretBytes::new([0u8; 32]);
        for (c, w) in wipe_state
            .as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(self.0.state.iter_mut())
        {
            *c = w.to_ne_bytes();
            *w = 0;
        }
        core::hint::black_box(&mut wipe_buf);
        core::hint::black_box(&mut wipe_state);
    }
}

/// `xSHA256` expansion to 66 bytes for a precomputed midstate.
fn xsha256_66(midstate: [u32; 8], parts: &[&[u8]]) -> Result<SecretBytes<66>> {
    let mut total = 0u64;
    for part in parts {
        total = total.saturating_add(part.len() as u64);
    }
    if total >= (1u64 << 32) {
        return Err(Error::MessageTooLong);
    }
    let mut h = SecretSha256::from_midstate(midstate);
    h.update(&(total as u32).to_be_bytes());
    for part in parts {
        h.update(part);
    }
    let mut out = SecretBytes::new([0u8; 66]);
    let b0 = h.finalize_counter(0);
    let b1 = h.finalize_counter(1);
    let b2 = h.finalize_counter(2);
    out[0..32].copy_from_slice(&*b0);
    out[32..64].copy_from_slice(&*b1);
    out[64..66].copy_from_slice(&b2[..2]);
    Ok(out)
}

#[cfg(feature = "cshake")]
fn cshake128_66(tag: &[u8], parts: &[&[u8]]) -> SecretBytes<66> {
    use tiny_keccak::{CShake, Hasher, Xof};
    let mut xof = CShake::v128(b"", tag);
    for part in parts {
        xof.update(part);
    }
    let mut out = SecretBytes::new([0u8; 66]);
    xof.squeeze(&mut *out);
    out
}

#[cfg(feature = "cshake")]
fn shake128_padded_66(tag: &[u8], parts: &[&[u8]]) -> SecretBytes<66> {
    use tiny_keccak::{Hasher, Shake, Xof};
    debug_assert!(tag.len() <= 167);
    let mut block = [0u8; 168];
    block[0] = tag.len() as u8;
    block[1..1 + tag.len()].copy_from_slice(tag);
    let mut xof = Shake::v128();
    xof.update(&block);
    for part in parts {
        xof.update(part);
    }
    let mut out = SecretBytes::new([0u8; 66]);
    xof.squeeze(&mut *out);
    out
}

/// Customizable extendable-output function for nonce derivation in
/// `bip-schnorr-secp521r1`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum NonceXof {
    /// Default `xSHA256` built on tagged SHA-256 (zero Keccak dependency).
    #[default]
    XSha256,
    /// Optional SP 800-185 `cSHAKE128` (`N = ""`, `S = tag`).
    #[cfg(feature = "cshake")]
    CShake128,
    /// Optional block-padded FIPS 202 `SHAKE128`.
    #[cfg(feature = "cshake")]
    Shake128,
}

impl NonceXof {
    pub(crate) fn expand_aux(self, aux: &[u8; 32], pk_bytes: &[u8; 66]) -> Result<SecretBytes<66>> {
        let parts: [&[u8]; 2] = [aux, pk_bytes];
        match self {
            Self::XSha256 => xsha256_66(MIDSTATE_AUX, &parts),
            #[cfg(feature = "cshake")]
            Self::CShake128 => Ok(cshake128_66(b"secp521r1-schnorr/aux", &parts)),
            #[cfg(feature = "cshake")]
            Self::Shake128 => Ok(shake128_padded_66(b"secp521r1-schnorr/aux", &parts)),
        }
    }

    pub(crate) fn expand_nonce(
        self,
        masked: &[u8; 66],
        pk_bytes: &[u8; 66],
        msg: &[u8],
    ) -> Result<SecretBytes<66>> {
        let parts: [&[u8]; 3] = [masked, pk_bytes, msg];
        match self {
            Self::XSha256 => {
                if (msg.len() as u64) >= MAX_SIGN_MSG_LEN {
                    return Err(Error::MessageTooLong);
                }
                xsha256_66(MIDSTATE_NONCE, &parts)
            }
            #[cfg(feature = "cshake")]
            Self::CShake128 => Ok(cshake128_66(b"secp521r1-schnorr/nonce", &parts)),
            #[cfg(feature = "cshake")]
            Self::Shake128 => Ok(shake128_padded_66(b"secp521r1-schnorr/nonce", &parts)),
        }
    }

    #[cfg(feature = "adaptor")]
    pub(crate) fn expand_adaptor_nonce(
        self,
        masked: &[u8; 66],
        pk_bytes: &[u8; 66],
        adaptor_bytes: &[u8; 66],
        msg: &[u8],
    ) -> Result<SecretBytes<66>> {
        let parts: [&[u8]; 4] = [masked, pk_bytes, adaptor_bytes, msg];
        match self {
            Self::XSha256 => {
                if (msg.len() as u64) >= MAX_ADAPTOR_MSG_LEN {
                    return Err(Error::MessageTooLong);
                }
                xsha256_66(MIDSTATE_ADAPTOR_NONCE, &parts)
            }
            #[cfg(feature = "cshake")]
            Self::CShake128 => Ok(cshake128_66(b"secp521r1-schnorr/adaptor/nonce", &parts)),
            #[cfg(feature = "cshake")]
            Self::Shake128 => Ok(shake128_padded_66(
                b"secp521r1-schnorr/adaptor/nonce",
                &parts,
            )),
        }
    }
}

/// RFC 8439 ChaCha20 keystream generator for deterministic `BatchVerify`
/// 128-bit randomizers seeded from `SHA256(z_1 || ... || z_u)`.
pub(crate) struct ChaCha20 {
    key: [u32; 8],
    counter: u32,
    block: [u8; 64],
    pos: usize,
}

impl ChaCha20 {
    pub fn new(seed: &[u8; 32]) -> Self {
        let mut key = [0u32; 8];
        for (w, &c) in key.iter_mut().zip(seed.as_chunks::<4>().0) {
            *w = u32::from_le_bytes(c);
        }
        Self {
            key,
            counter: 0,
            block: [0; 64],
            pos: 64,
        }
    }

    fn refill(&mut self) {
        const CONSTANTS: [u32; 4] = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574];
        let initial = [
            CONSTANTS[0],
            CONSTANTS[1],
            CONSTANTS[2],
            CONSTANTS[3],
            self.key[0],
            self.key[1],
            self.key[2],
            self.key[3],
            self.key[4],
            self.key[5],
            self.key[6],
            self.key[7],
            self.counter,
            0,
            0,
            0,
        ];
        self.counter = self.counter.wrapping_add(1);
        let mut s = initial;
        for _ in 0..10 {
            quarter_round(&mut s, 0, 4, 8, 12);
            quarter_round(&mut s, 1, 5, 9, 13);
            quarter_round(&mut s, 2, 6, 10, 14);
            quarter_round(&mut s, 3, 7, 11, 15);
            quarter_round(&mut s, 0, 5, 10, 15);
            quarter_round(&mut s, 1, 6, 11, 12);
            quarter_round(&mut s, 2, 7, 8, 13);
            quarter_round(&mut s, 3, 4, 9, 14);
        }
        for (chunk, (a, b)) in self
            .block
            .as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(s.iter().zip(initial))
        {
            *chunk = a.wrapping_add(b).to_le_bytes();
        }
        self.pos = 0;
    }

    pub fn next_16(&mut self) -> [u8; 16] {
        if self.pos == 64 {
            self.refill();
        }
        let out: [u8; 16] = self.block[self.pos..self.pos + 16].try_into().unwrap();
        self.pos += 16;
        out
    }
}

#[inline(always)]
fn quarter_round(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]);
    s[d] ^= s[a];
    s[d] = s[d].rotate_left(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] ^= s[c];
    s[b] = s[b].rotate_left(12);
    s[a] = s[a].wrapping_add(s[b]);
    s[d] ^= s[a];
    s[d] = s[d].rotate_left(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] ^= s[c];
    s[b] = s[b].rotate_left(7);
}

/// Framed SHAKE256 helper for opt-in experimental `musig2` and `hd` modules
/// (compatible with Go `Roasbeef/libp521` `47c384f558` transcripts).
#[cfg(any(feature = "musig2", feature = "hd"))]
pub(crate) mod framed_shake256 {
    use crate::backend::{Scalar, SecretBytes};
    use tiny_keccak::{Hasher, Shake, Xof};

    const PROFILE: &[u8] = b"libp521/v6";

    fn frame(xof: &mut Shake, data: &[u8]) {
        xof.update(&(data.len() as u64).to_be_bytes());
        xof.update(data);
    }

    pub(crate) fn expand<const N: usize>(tag: &str, parts: &[&[u8]]) -> [u8; N] {
        let mut xof = Shake::v256();
        frame(&mut xof, PROFILE);
        frame(&mut xof, b"SHAKE256");
        frame(&mut xof, tag.as_bytes());
        xof.update(&(N as u64).to_be_bytes());
        for part in parts {
            frame(&mut xof, part);
        }
        let mut out = [0u8; N];
        xof.squeeze(&mut out);
        out
    }

    pub(crate) fn reduce_masked(raw: &[u8; 66]) -> Scalar {
        let mut buf = SecretBytes::new(*raw);
        buf[0] &= 1;
        Scalar::reduce_secret(&mut buf)
    }

    #[cfg(feature = "musig2")]
    pub(crate) fn draw_scalar(tag: &str, parts: &[&[u8]]) -> Scalar {
        let buf = SecretBytes::new(expand::<66>(tag, parts));
        reduce_masked(&buf)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_nist_vectors() {
        let mut h = Sha256::new();
        h.update(b"abc");
        assert_eq!(
            hex::encode(h.finalize()),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        let mut h = Sha256::new();
        h.update(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq");
        assert_eq!(
            hex::encode(h.finalize()),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn precomputed_midstates_match_runtime_tagged_hash() {
        let runtime = |tag: &[u8]| {
            let mut t = Sha256::new();
            t.update(tag);
            let td = t.finalize();
            let mut h = Sha256::new();
            h.update(&td);
            h.update(&td);
            h.update(b"payload");
            h.finalize()
        };
        let from_mid = |mid: [u32; 8]| {
            let mut h = Sha256::from_midstate(mid);
            h.update(b"payload");
            h.finalize()
        };
        assert_eq!(from_mid(MIDSTATE_AUX), runtime(b"secp521r1-schnorr/aux"));
        assert_eq!(
            from_mid(MIDSTATE_NONCE),
            runtime(b"secp521r1-schnorr/nonce")
        );
        assert_eq!(
            from_mid(MIDSTATE_CHALLENGE),
            runtime(b"secp521r1-schnorr/challenge")
        );
        // Verify exact midstates match the BIP / C reference constants.
        assert_eq!(
            MIDSTATE_AUX,
            [
                0x824dede1, 0x9f3353d1, 0x1500ffd9, 0x14b00ed8, 0x430138a1, 0x7d3e6128, 0x83914cb7,
                0xb6e1a997
            ]
        );
        assert_eq!(
            MIDSTATE_NONCE,
            [
                0x04c6f763, 0x959e1aeb, 0x9dc34240, 0x21a2f1ef, 0xd48b9f8c, 0x96d03ff2, 0x0ef3d270,
                0x02291f28
            ]
        );
    }

    #[test]
    fn chacha20_rfc8439_zero_nonce_counter_zero() {
        // Test vector: all-zero key and zero nonce, counter 0 -> RFC 8439 section 2.3.2
        // First 64 bytes of ChaCha20(key=0, counter=0, nonce=0):
        // 76b8e0ada0f13d90405d6ae55386bd28 bdd219b8a08ded1aa836efcc8b770dc7 ...
        let mut rng = ChaCha20::new(&[0u8; 32]);
        assert_eq!(
            hex::encode(rng.next_16()),
            "76b8e0ada0f13d90405d6ae55386bd28"
        );
        assert_eq!(
            hex::encode(rng.next_16()),
            "bdd219b8a08ded1aa836efcc8b770dc7"
        );
    }
}
