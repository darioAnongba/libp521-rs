//! Deterministic `bip-schnorr-secp521r1` batch verification with 128-bit
//! ChaCha20 randomizers and multi-scalar comb verification.

#[cfg(feature = "alloc")]
use crate::backend::Point;
use crate::backend::{Context, Work};
use crate::fastp::{self, Claim};
use crate::hash::{ChaCha20, Sha256, challenge};
use crate::wire::{decode_signature, typed_point_to_sec1};
use crate::{PublicKey, Result, Signature};

#[cfg(feature = "alloc")]
use alloc::vec;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

/// A batch verification entry with an already-decoded public key and signature.
#[derive(Clone, Copy)]
pub struct Item<'a> {
    /// Validated public key.
    pub key: PublicKey,
    /// Original message bytes (arbitrary length, possibly empty).
    pub message: &'a [u8],
    /// Parsed signature (curve membership of `R` is checked during verification).
    pub signature: &'a Signature,
}

/// A batch verification entry with raw wire-encoded public key and signature bytes.
///
/// Use [`verify_encoded`] when public keys are not yet decoded: it decompresses
/// both public keys and nonce points in 16-point batches before running the
/// multi-scalar comb.
#[derive(Clone, Copy)]
pub struct EncodedItem<'a> {
    /// Wire-encoded 66-byte typed public key (`0x08..=0x0B`).
    pub key: &'a [u8; 66],
    /// Original message bytes (arbitrary length, possibly empty).
    pub message: &'a [u8],
    /// Wire-encoded 131-byte typed signature (`0x18..=0x1F`).
    pub signature: &'a [u8; 131],
}

/// Verify a batch of signatures using the process-wide context and thread-local
/// scratch buffers.
///
/// Empty batches succeed vacuously. Singletons run deterministic single
/// verification. Larger batches derive 128-bit randomizers via `SHA256` +
/// RFC 8439 ChaCha20 over all inputs and verify with `fastp`'s multi-scalar
/// comb (false-accept probability at most `2^-128`).
#[cfg(feature = "std")]
pub fn verify(items: &[Item<'_>]) -> Result<()> {
    crate::backend::with_global_batch(|ctx, work, room| ctx.verify_batch(work, room, items))
}

/// Verify a batch of wire-encoded `(pk, message, sig)` tuples using batched
/// point decompression and multi-scalar comb verification.
#[cfg(feature = "std")]
pub fn verify_encoded(items: &[EncodedItem<'_>]) -> Result<()> {
    crate::backend::with_global_batch(|ctx, work, room| ctx.verify_batch_encoded(work, room, items))
}

impl Context<'_> {
    /// Verify a batch of [`Item`]s in a caller-owned context.
    ///
    /// `room` must have at least [`crate::BATCH_ROOM_WORDS`] words (`~264 KiB`).
    /// Under `no_std` without `alloc`, batches of up to 83 items are verified
    /// without heap allocation; larger batches require the `alloc` feature or
    /// chunking into groups of at most 83 items.
    pub fn verify_batch(
        &self,
        work: &mut Work,
        room: &mut [u64],
        items: &[Item<'_>],
    ) -> Result<()> {
        match items {
            [] => return Ok(()),
            [item] => return self.verify(work, &item.key, item.message, item.signature),
            _ => {}
        }

        // Hash all inputs first so every randomizer binds to the complete batch.
        let mut hasher = Sha256::new();
        for item in items {
            hasher.update(&item.key.to_bytes());
            hasher.update(item.signature.as_bytes());
            hasher.update(&(item.message.len() as u64).to_be_bytes());
            hasher.update(item.message);
        }
        let seed = hasher.finalize();
        let mut rng = ChaCha20::new(&seed);

        #[cfg(feature = "alloc")]
        {
            self.verify_batch_alloc(work, room, items, &mut rng)
        }
        #[cfg(not(feature = "alloc"))]
        {
            self.verify_batch_stack(work, room, items, &mut rng)
        }
    }

    #[cfg(feature = "alloc")]
    fn verify_batch_alloc(
        &self,
        work: &mut Work,
        room: &mut [u64],
        items: &[Item<'_>],
        rng: &mut ChaCha20,
    ) -> Result<()> {
        let n = items.len();
        let mut sec1_buf = Vec::with_capacity(n * 67);
        let mut claims = Vec::with_capacity(n);
        let mut random = Vec::with_capacity(n);

        for item in items {
            let dec = decode_signature(item.signature.as_bytes())?;
            let sec1 = typed_point_to_sec1(&dec.r_typed)?;
            sec1_buf.extend_from_slice(&sec1);
            let e32 = challenge(&dec.r_typed, &item.key.to_bytes(), item.message);
            let mut h = [0u8; 66];
            h[34..].copy_from_slice(&e32);
            claims.push(Claim {
                key: item.key.point(),
                r: fastp::Point([[0; 66]; 2]),
                s: dec.s_raw,
                h,
            });
            random.push(rng.next_16());
        }

        let mut r_points = vec![fastp::Point([[0; 66]; 2]); n];
        self.decompress_many(work, &mut r_points, &sec1_buf)?;
        for (claim, r) in claims.iter_mut().zip(r_points) {
            claim.r = r;
        }
        self.check_claims(work, room, &claims, &random)
    }

    #[cfg(not(feature = "alloc"))]
    fn verify_batch_stack(
        &self,
        work: &mut Work,
        room: &mut [u64],
        items: &[Item<'_>],
        rng: &mut ChaCha20,
    ) -> Result<()> {
        const CHUNK: usize = 83;
        for chunk in items.chunks(CHUNK) {
            let n = chunk.len();
            let mut sec1_buf = [0u8; CHUNK * 67];
            let mut r_points = [fastp::Point([[0; 66]; 2]); CHUNK];
            let mut claims = [Claim {
                key: fastp::Point([[0; 66]; 2]),
                r: fastp::Point([[0; 66]; 2]),
                s: [0; 66],
                h: [0; 66],
            }; CHUNK];
            let mut random = [[0u8; 16]; CHUNK];

            for (i, item) in chunk.iter().enumerate() {
                let dec = decode_signature(item.signature.as_bytes())?;
                let sec1 = typed_point_to_sec1(&dec.r_typed)?;
                sec1_buf[i * 67..(i + 1) * 67].copy_from_slice(&sec1);
                let e32 = challenge(&dec.r_typed, &item.key.to_bytes(), item.message);
                let mut h = [0u8; 66];
                h[34..].copy_from_slice(&e32);
                claims[i] = Claim {
                    key: item.key.point(),
                    r: fastp::Point([[0; 66]; 2]),
                    s: dec.s_raw,
                    h,
                };
                random[i] = rng.next_16();
            }

            self.decompress_many(work, &mut r_points[..n], &sec1_buf[..n * 67])?;
            for i in 0..n {
                claims[i].r = r_points[i];
            }
            self.check_claims(work, room, &claims[..n], &random[..n])?;
        }
        Ok(())
    }

    /// Verify a batch of wire-encoded [`EncodedItem`]s, batch-decompressing both
    /// public keys and `R` points in 16-point groups.
    #[cfg(feature = "alloc")]
    pub fn verify_batch_encoded(
        &self,
        work: &mut Work,
        room: &mut [u64],
        items: &[EncodedItem<'_>],
    ) -> Result<()> {
        match items {
            [] => return Ok(()),
            [item] => {
                let pk = self.parse_public_key(work, item.key)?;
                let sig = Signature::from_bytes(item.signature)?;
                return self.verify(work, &pk, item.message, &sig);
            }
            _ => {}
        }

        let n = items.len();
        let mut hasher = Sha256::new();
        let mut sec1_buf = Vec::with_capacity(2 * n * 67);
        let mut claims = Vec::with_capacity(n);

        for item in items {
            hasher.update(item.key);
            hasher.update(item.signature);
            hasher.update(&(item.message.len() as u64).to_be_bytes());
            hasher.update(item.message);

            let pk_sec1 = typed_point_to_sec1(item.key)?;
            let dec = decode_signature(item.signature)?;
            let r_sec1 = typed_point_to_sec1(&dec.r_typed)?;

            sec1_buf.extend_from_slice(&pk_sec1);
            sec1_buf.extend_from_slice(&r_sec1);

            let e32 = challenge(&dec.r_typed, item.key, item.message);
            let mut h = [0u8; 66];
            h[34..].copy_from_slice(&e32);
            claims.push(Claim {
                key: Point::from(fastp::Point([[0; 66]; 2])),
                r: Point::from(fastp::Point([[0; 66]; 2])),
                s: dec.s_raw,
                h,
            });
        }

        let seed = hasher.finalize();
        let mut rng = ChaCha20::new(&seed);
        let mut random = Vec::with_capacity(n);
        for _ in 0..n {
            random.push(rng.next_16());
        }

        let mut points = vec![fastp::Point([[0; 66]; 2]); 2 * n];
        self.decompress_many(work, &mut points, &sec1_buf)?;
        for i in 0..n {
            claims[i].key = points[2 * i];
            claims[i].r = points[2 * i + 1];
        }
        self.check_claims(work, room, &claims, &random)
    }
}
