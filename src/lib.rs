//! Fast, `no_std`-compatible Schnorr signatures over secp521r1 (NIST P-521),
//! implementing `bip-schnorr-secp521r1`.
//!
//! # Default feature set
//!
//! By default (`std` + `asm`), the crate provides:
//! - Typed 66-byte public keys (`0x08..=0x0B`), 66-byte secret keys
//!   (`0x10`/`0x14`), and 131-byte signatures (`0x18..=0x1F`), plus SEC 1
//!   compressed point conversions.
//! - Constant-time signing with `xSHA256` nonce derivation and self-verification
//!   before release (zero Keccak dependency).
//! - Fast single verification with a 256-bit-challenge 43-column comb and zero
//!   field square roots.
//! - Reusable prepared verification tables ([`Verifier`]) using an 8-column dual
//!   comb.
//! - Deterministic `BatchVerify` ([`batch`]) with 128-bit ChaCha20 randomizers
//!   and batched point decompression.
//!
//! Optional features:
//! - `cshake`: enables SP 800-185 `cSHAKE128` and block-padded `SHAKE128`
//!   alternative signing cXOFs per `bip-schnorr-secp521r1`.
//! - `adaptor`: opt-in experimental Schnorr adaptor signatures (132-byte
//!   pre-signatures completing to standard 131-byte signatures).
//! - `musig2`: opt-in experimental ordered MuSig2 multi-signatures.
//! - `hd`: opt-in experimental HD key derivation.
//! - `experimental`: enables `adaptor`, `musig2`, and `hd` together.
//! - Disable `default-features` for zero-allocation `no_std` operation via
//!   [`BaseContext`], [`Context`], and [`Work`].

#![cfg_attr(all(doctest, feature = "std"), doc = include_str!("../README.md"))]
#![no_std]
#![deny(unsafe_code)]
#![deny(missing_docs)]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

mod backend;
pub mod batch;
#[allow(unsafe_code, dead_code, missing_docs, unused_imports, clippy::all)]
mod fastp;
mod hash;
mod scalar_bytes;
mod sha256;
mod wire;

#[cfg(feature = "adaptor")]
pub mod adaptor;
#[cfg(feature = "hd")]
pub mod hd;
#[cfg(feature = "musig2")]
pub mod musig2;
#[cfg(feature = "serde")]
mod serde_impl;

pub use backend::{
    BASE_WORDS, BATCH_ROOM_WORDS, BaseContext, Context, EXTEND_WORDS, SecretBytes, VERIFIER_WORDS,
    Work,
};
pub use hash::NonceXof;

use backend::{Point, Scalar};
use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::str::FromStr;
use wire::{
    decode_secret, decode_signature, encode_point, encode_sec1, encode_secret, encode_signature,
    typed_point_to_sec1, validate_sec1_header,
};

#[cfg(feature = "alloc")]
use alloc::boxed::Box;
#[cfg(feature = "std")]
use std::sync::OnceLock;

/// Failure to parse, derive, sign, or verify.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Noncanonical scalar, invalid scalar header, or forbidden zero.
    Scalar,
    /// Invalid point header, coordinate out of range, off-curve, or infinity.
    Point,
    /// Invalid signature header (`not in 0x18..=0x1F`).
    Signature,
    /// Message exceeds the `xSHA256` 32-bit input length bound.
    MessageTooLong,
    /// Signature or pre-signature equation failed.
    Verification,
    /// Operating system entropy source failed.
    Random,
    /// Invalid HD seed length (expected 32..=64 bytes).
    #[cfg(feature = "hd")]
    Seed,
    /// Invalid 146-byte HD key envelope.
    #[cfg(feature = "hd")]
    Envelope,
    /// HD derivation depth overflow (maximum 255).
    #[cfg(feature = "hd")]
    Depth,
    /// Hardened derivation requires a secret key.
    #[cfg(feature = "hd")]
    Hardened,
    /// Invalid MuSig2 roster, nonce commitment, or partial signature.
    #[cfg(feature = "musig2")]
    Session,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "secp521r1 error: {self:?}")
    }
}

impl core::error::Error for Error {}

/// Result alias using [`Error`].
pub type Result<T> = core::result::Result<T, Error>;

/// A validated finite point on secp521r1.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PublicKey(pub(crate) Point);

impl PublicKey {
    /// Encoded length in bytes of the typed `bip-schnorr-secp521r1` format.
    pub const SIZE: usize = 66;
    /// Encoded length in bytes of the SEC 1 compressed format.
    pub const SEC1_SIZE: usize = 67;

    #[cfg(any(feature = "adaptor", feature = "musig2", feature = "hd"))]
    pub(crate) fn from_point(point: Point) -> Self {
        Self(point)
    }

    pub(crate) fn point(self) -> Point {
        self.0
    }

    /// Encode into the 66-byte typed format (`0x08..=0x0B || x[1..66]`).
    pub fn to_bytes(self) -> [u8; 66] {
        encode_point(&self.0.0[0], &self.0.0[1])
    }

    /// Encode into 67-byte SEC 1 compressed form (`0x02`/`0x03 || x[0..66]`).
    pub fn to_sec1_bytes(self) -> [u8; 67] {
        encode_sec1(&self.0.0[0], &self.0.0[1])
    }

    /// Encode into 133-byte SEC 1 uncompressed form (`0x04 || x || y`).
    pub fn to_uncompressed_bytes(self) -> [u8; 133] {
        let mut out = [0u8; 133];
        out[0] = 0x04;
        out[1..67].copy_from_slice(&self.0.0[0]);
        out[67..133].copy_from_slice(&self.0.0[1]);
        out
    }

    /// Return the negated point `(x, p - y)`.
    pub fn negated(self) -> Self {
        Self(backend::negate_point(self.0))
    }

    /// Parse a 66-byte typed public key (`0x08..=0x0B`).
    #[cfg(feature = "std")]
    pub fn from_bytes(bytes: &[u8; 66]) -> Result<Self> {
        backend::with_global(|ctx, work| ctx.parse_public_key(work, bytes))
    }

    /// Parse a typed public key from a byte slice (must be 66 bytes).
    #[cfg(feature = "std")]
    pub fn from_slice(slice: &[u8]) -> Result<Self> {
        let bytes: &[u8; 66] = slice.try_into().map_err(|_| Error::Point)?;
        Self::from_bytes(bytes)
    }

    /// Parse a 67-byte SEC 1 compressed public key (`0x02`/`0x03 || x`).
    #[cfg(feature = "std")]
    pub fn from_sec1_bytes(bytes: &[u8; 67]) -> Result<Self> {
        backend::with_global(|ctx, work| ctx.parse_public_key_sec1(work, bytes))
    }

    /// Verify a `bip-schnorr-secp521r1` signature against `msg`.
    #[cfg(feature = "std")]
    pub fn verify(&self, msg: &[u8], signature: &Signature) -> Result<()> {
        backend::with_global(|ctx, work| ctx.verify(work, self, msg, signature))
    }

    /// Parse and verify a raw 131-byte signature against `msg`.
    #[cfg(feature = "std")]
    pub fn verify_bytes(&self, msg: &[u8], signature: &[u8; 131]) -> Result<()> {
        let sig = Signature::from_bytes(signature)?;
        self.verify(msg, &sig)
    }

    /// Build a reusable prepared [`Verifier`] for repeated signature checks
    /// under this public key (`~220 KiB` precomputed table).
    #[cfg(feature = "std")]
    pub fn prepare_verifier(&self) -> Verifier {
        backend::with_global(|ctx, work| ctx.prepare_verifier(work, *self))
    }

    /// Return `self + tweak * G` for a canonical raw 66-byte scalar `< n`.
    /// Fails if `tweak >= n` or the resulting point is infinity.
    #[cfg(feature = "std")]
    pub fn tweak_add(&self, tweak: &[u8; 66]) -> Result<Self> {
        backend::with_global(|ctx, work| ctx.tweak_public_key(work, *self, tweak))
    }
}

impl fmt::Debug for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PublicKey({self})")
    }
}

impl fmt::Display for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut buf = [0u8; 132];
        f.write_str(encode_hex_buf(&self.to_bytes(), &mut buf))
    }
}

impl Hash for PublicKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.to_bytes().hash(state);
    }
}

impl PartialOrd for PublicKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for PublicKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.to_bytes().cmp(&other.to_bytes())
    }
}

impl From<PublicKey> for [u8; 66] {
    fn from(pk: PublicKey) -> Self {
        pk.to_bytes()
    }
}

#[cfg(feature = "std")]
impl TryFrom<&[u8]> for PublicKey {
    type Error = Error;
    fn try_from(slice: &[u8]) -> Result<Self> {
        Self::from_slice(slice)
    }
}

#[cfg(feature = "std")]
impl FromStr for PublicKey {
    type Err = Error;
    fn from_str(s: &str) -> Result<Self> {
        let bytes = decode_hex_array::<66>(s).map_err(|()| Error::Point)?;
        Self::from_bytes(&bytes)
    }
}

/// A 131-byte `bip-schnorr-secp521r1` Schnorr signature (`0x18..=0x1F || x(R)[1..66] || s[1..66]`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Signature([u8; 131]);

impl Signature {
    /// Encoded signature length in bytes.
    pub const SIZE: usize = 131;

    /// Validate header (`0x18..=0x1F`), `x(R) < p`, and `0 <= s < n`.
    ///
    /// Curve membership of `x(R)` is checked during verification.
    pub fn from_bytes(bytes: &[u8; 131]) -> Result<Self> {
        let _ = decode_signature(bytes)?;
        Ok(Self(*bytes))
    }

    /// Parse a signature from a byte slice (must be 131 bytes).
    pub fn from_slice(slice: &[u8]) -> Result<Self> {
        let bytes: &[u8; 131] = slice.try_into().map_err(|_| Error::Signature)?;
        Self::from_bytes(bytes)
    }

    /// Return the raw 131-byte signature array.
    pub const fn to_bytes(self) -> [u8; 131] {
        self.0
    }

    /// Borrow the raw 131-byte signature array.
    pub const fn as_bytes(&self) -> &[u8; 131] {
        &self.0
    }
}

impl AsRef<[u8]> for Signature {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl fmt::Debug for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Signature({self})")
    }
}

impl fmt::Display for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut buf = [0u8; 262];
        f.write_str(encode_hex_buf(&self.0, &mut buf))
    }
}

impl Hash for Signature {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl PartialOrd for Signature {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Signature {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.cmp(&other.0)
    }
}

impl From<Signature> for [u8; 131] {
    fn from(sig: Signature) -> Self {
        sig.0
    }
}

impl TryFrom<[u8; 131]> for Signature {
    type Error = Error;
    fn try_from(bytes: [u8; 131]) -> Result<Self> {
        Self::from_bytes(&bytes)
    }
}

impl TryFrom<&[u8]> for Signature {
    type Error = Error;
    fn try_from(slice: &[u8]) -> Result<Self> {
        Self::from_slice(slice)
    }
}

impl FromStr for Signature {
    type Err = Error;
    fn from_str(s: &str) -> Result<Self> {
        let bytes = decode_hex_array::<131>(s).map_err(|()| Error::Signature)?;
        Self::from_bytes(&bytes)
    }
}

pub(crate) fn encode_hex_buf<'a, const N: usize, const HEX: usize>(
    bytes: &[u8; N],
    buf: &'a mut [u8; HEX],
) -> &'a str {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    debug_assert_eq!(HEX, 2 * N);
    for (i, &b) in bytes.iter().enumerate() {
        buf[2 * i] = DIGITS[(b >> 4) as usize];
        buf[2 * i + 1] = DIGITS[(b & 0x0f) as usize];
    }
    // SAFETY-free: buf contains exclusively ASCII hex digits.
    core::str::from_utf8(buf).expect("ASCII hex digits")
}

pub(crate) fn decode_hex_array<const N: usize>(s: &str) -> core::result::Result<[u8; N], ()> {
    let raw = s.as_bytes();
    if raw.len() != 2 * N {
        return Err(());
    }
    let nibble = |c: u8| -> core::result::Result<u8, ()> {
        match c {
            b'0'..=b'9' => Ok(c - b'0'),
            b'a'..=b'f' => Ok(c - b'a' + 10),
            b'A'..=b'F' => Ok(c - b'A' + 10),
            _ => Err(()),
        }
    };
    let mut out = [0u8; N];
    for (i, dst) in out.iter_mut().enumerate() {
        *dst = (nibble(raw[2 * i])? << 4) | nibble(raw[2 * i + 1])?;
    }
    Ok(out)
}

/// A validated nonzero secp521r1 secret key (`1 <= d < n`), zeroized on drop.
pub struct SecretKey {
    scalar: SecretBytes<66>,
    #[cfg(feature = "std")]
    public: OnceLock<PublicKey>,
    #[cfg(feature = "std")]
    verifier: OnceLock<Verifier>,
}

impl SecretKey {
    /// Encoded length in bytes of the typed `bip-schnorr-secp521r1` format (`0x10`/`0x14`).
    pub const SIZE: usize = 66;

    pub(crate) fn from_scalar_unchecked(scalar: SecretBytes<66>) -> Self {
        Self {
            scalar,
            #[cfg(feature = "std")]
            public: OnceLock::new(),
            #[cfg(feature = "std")]
            verifier: OnceLock::new(),
        }
    }

    #[cfg(feature = "adaptor")]
    pub(crate) fn raw_scalar(&self) -> &SecretBytes<66> {
        &self.scalar
    }

    pub(crate) fn scalar(&self) -> Scalar {
        Scalar::from_secret(&self.scalar)
    }

    /// Import a 66-byte typed `bip-schnorr-secp521r1` secret key (`0x10` or `0x14`).
    pub fn from_bytes(bytes: &[u8; 66]) -> Result<Self> {
        let raw = decode_secret(bytes)?;
        Ok(Self::from_scalar_unchecked(SecretBytes::new(raw)))
    }

    /// Import a typed secret key from a byte slice (must be 66 bytes).
    pub fn from_slice(slice: &[u8]) -> Result<Self> {
        let bytes: &[u8; 66] = slice.try_into().map_err(|_| Error::Scalar)?;
        Self::from_bytes(bytes)
    }

    /// Import a raw 66-byte big-endian nonzero canonical scalar (`1 <= d < n`).
    pub fn from_scalar_bytes(bytes: &[u8; 66]) -> Result<Self> {
        let secret = Scalar::secret(bytes)?;
        Ok(Self::from_scalar_unchecked(secret))
    }

    /// Export the 66-byte typed `bip-schnorr-secp521r1` secret key (`0x10` or `0x14`).
    pub fn to_bytes(&self) -> SecretBytes<66> {
        SecretBytes::new(encode_secret(&self.scalar))
    }

    /// Export the raw 66-byte big-endian scalar (`0x00`/`0x01 || d[1..66]`).
    pub fn to_scalar_bytes(&self) -> SecretBytes<66> {
        self.scalar.clone()
    }

    /// Generate a fresh secret key using OS randomness (`bip-schnorr-secp521r1` `SecKeyGen`).
    #[cfg(feature = "std")]
    pub fn generate() -> Result<Self> {
        let mut raw = SecretBytes::zero();
        getrandom::fill(&mut *raw).map_err(|_| Error::Random)?;
        #[cfg(secp521r1_ct)]
        ct_probe::secret(&mut *raw);
        raw[0] &= 1;
        Self::from_scalar_bytes(&raw)
    }

    /// Generate a fresh secret key from any `rand_core` cryptographic RNG (`no_std`-compatible).
    #[cfg(feature = "rand-core")]
    pub fn generate_with_rng<R: rand_core::RngCore + rand_core::CryptoRng>(
        rng: &mut R,
    ) -> Result<Self> {
        let mut raw = SecretBytes::zero();
        rng.try_fill_bytes(&mut *raw).map_err(|_| Error::Random)?;
        #[cfg(secp521r1_ct)]
        ct_probe::secret(&mut *raw);
        raw[0] &= 1;
        Self::from_scalar_bytes(&raw)
    }

    /// Derive and cache the corresponding [`PublicKey`].
    #[cfg(feature = "std")]
    pub fn public_key(&self) -> PublicKey {
        *self
            .public
            .get_or_init(|| backend::with_global(|ctx, work| ctx.public_key(work, self)))
    }

    /// Prepare and cache a reusable [`Verifier`] for this key. Subsequent
    /// signing calls on this key also reuse the prepared table during their
    /// self-verification step.
    #[cfg(feature = "std")]
    pub fn prepare_verifier(&self) -> &Verifier {
        self.verifier.get_or_init(|| {
            let pk = self.public_key();
            backend::with_global(|ctx, work| ctx.prepare_verifier(work, pk))
        })
    }

    /// Sign `msg` with fresh 32-byte OS auxiliary randomness and default `xSHA256`.
    #[cfg(feature = "std")]
    pub fn sign(&self, msg: &[u8]) -> Result<Signature> {
        let mut aux = SecretBytes::new([0u8; 32]);
        getrandom::fill(&mut *aux).map_err(|_| Error::Random)?;
        #[cfg(secp521r1_ct)]
        ct_probe::secret(&mut *aux);
        self.sign_with_aux(msg, &aux)
    }

    /// Sign `msg` with 32-byte auxiliary randomness drawn from a `rand_core`
    /// cryptographic RNG and default `xSHA256`.
    #[cfg(all(feature = "std", feature = "rand-core"))]
    pub fn sign_with_rng<R: rand_core::RngCore + rand_core::CryptoRng>(
        &self,
        msg: &[u8],
        rng: &mut R,
    ) -> Result<Signature> {
        let mut aux = SecretBytes::new([0u8; 32]);
        rng.try_fill_bytes(&mut *aux).map_err(|_| Error::Random)?;
        #[cfg(secp521r1_ct)]
        ct_probe::secret(&mut *aux);
        self.sign_with_aux(msg, &aux)
    }

    /// Sign `msg` with explicit 32-byte auxiliary randomness and default `xSHA256`.
    #[cfg(feature = "std")]
    pub fn sign_with_aux(&self, msg: &[u8], aux_rand: &[u8; 32]) -> Result<Signature> {
        self.sign_with_xof(msg, aux_rand, NonceXof::XSha256)
    }

    /// Sign `msg` with explicit auxiliary randomness and a chosen [`NonceXof`].
    #[cfg(feature = "std")]
    pub fn sign_with_xof(
        &self,
        msg: &[u8],
        aux_rand: &[u8; 32],
        xof: NonceXof,
    ) -> Result<Signature> {
        let pk = self.public_key();
        let prepared = self.verifier.get();
        backend::with_global(|ctx, work| {
            ctx.sign_inner(work, self, pk, prepared, msg, aux_rand, xof)
        })
    }

    /// Return `(self + tweak) mod n` for a canonical raw 66-byte scalar `< n`.
    /// Fails if `tweak >= n` or the resulting scalar is zero.
    #[cfg(feature = "std")]
    pub fn tweak_add(&self, tweak: &[u8; 66]) -> Result<Self> {
        backend::with_global(|ctx, _| ctx.tweak_secret_key(self, tweak))
    }
}

impl TryFrom<[u8; 66]> for SecretKey {
    type Error = Error;
    fn try_from(bytes: [u8; 66]) -> Result<Self> {
        Self::from_bytes(&bytes)
    }
}

impl TryFrom<&[u8]> for SecretKey {
    type Error = Error;
    fn try_from(slice: &[u8]) -> Result<Self> {
        Self::from_slice(slice)
    }
}

/// A reusable prepared verifier bound to one [`PublicKey`] (`~220 KiB` table).
///
/// Uses an 8-column dual comb (8 doublings total, zero field square roots) for
/// very fast repeated verification under the same public key.
#[cfg(feature = "alloc")]
pub struct Verifier {
    key: PublicKey,
    table: fastp::Key<66, Box<[u64]>>,
}

#[cfg(feature = "alloc")]
impl Verifier {
    /// Return the underlying [`PublicKey`].
    pub const fn public_key(&self) -> PublicKey {
        self.key
    }

    /// Verify a `bip-schnorr-secp521r1` signature against `msg`.
    #[cfg(feature = "std")]
    pub fn verify(&self, msg: &[u8], signature: &Signature) -> Result<()> {
        backend::with_global(|ctx, work| ctx.verify_prepared(work, self, msg, signature))
    }

    /// Parse and verify a raw 131-byte signature against `msg`.
    #[cfg(feature = "std")]
    pub fn verify_bytes(&self, msg: &[u8], signature: &[u8; 131]) -> Result<()> {
        let sig = Signature::from_bytes(signature)?;
        self.verify(msg, &sig)
    }

    #[cfg(any(feature = "adaptor", feature = "musig2"))]
    pub(crate) fn key_table(&self) -> &fastp::Key<66, Box<[u64]>> {
        &self.table
    }
}

/// Caller-owned prepared verification key for zero-allocation `no_std` use.
pub struct PreparedKey<T> {
    key: PublicKey,
    table: fastp::Key<66, T>,
}

impl<T> PreparedKey<T> {
    /// Return the underlying [`PublicKey`].
    pub const fn public_key(&self) -> PublicKey {
        self.key
    }
}

impl Context<'_> {
    /// Parse a 66-byte typed public key (`0x08..=0x0B`).
    pub fn parse_public_key(&self, work: &mut Work, bytes: &[u8; 66]) -> Result<PublicKey> {
        let sec1 = typed_point_to_sec1(bytes)?;
        let point = self.decompress_one(work, &sec1)?;
        Ok(PublicKey(point))
    }

    /// Parse a 67-byte SEC 1 compressed public key (`0x02`/`0x03 || x`).
    pub fn parse_public_key_sec1(&self, work: &mut Work, bytes: &[u8; 67]) -> Result<PublicKey> {
        validate_sec1_header(bytes)?;
        let point = self.decompress_one(work, bytes)?;
        Ok(PublicKey(point))
    }

    /// Derive the [`PublicKey`] for `sk`.
    pub fn public_key(&self, work: &mut Work, sk: &SecretKey) -> PublicKey {
        let point = self
            .generator_mul(work, &sk.scalar)
            .expect("SecretKey scalar is validated in 1..n");
        PublicKey(point)
    }

    /// Sign `msg` with default `xSHA256` and explicit 32-byte auxiliary randomness.
    pub fn sign(
        &self,
        work: &mut Work,
        sk: &SecretKey,
        msg: &[u8],
        aux_rand: &[u8; 32],
    ) -> Result<Signature> {
        self.sign_with_xof(work, sk, msg, aux_rand, NonceXof::XSha256)
    }

    /// Sign `msg` with default `xSHA256` and 32-byte auxiliary randomness drawn
    /// from a `rand_core` cryptographic RNG (`no_std`-compatible).
    #[cfg(feature = "rand-core")]
    pub fn sign_with_rng<R: rand_core::RngCore + rand_core::CryptoRng>(
        &self,
        work: &mut Work,
        sk: &SecretKey,
        msg: &[u8],
        rng: &mut R,
    ) -> Result<Signature> {
        let mut aux = SecretBytes::new([0u8; 32]);
        rng.try_fill_bytes(&mut *aux).map_err(|_| Error::Random)?;
        #[cfg(secp521r1_ct)]
        ct_probe::secret(&mut *aux);
        self.sign(work, sk, msg, &aux)
    }

    /// Sign `msg` with explicit auxiliary randomness and [`NonceXof`].
    pub fn sign_with_xof(
        &self,
        work: &mut Work,
        sk: &SecretKey,
        msg: &[u8],
        aux_rand: &[u8; 32],
        xof: NonceXof,
    ) -> Result<Signature> {
        let pk = self.public_key(work, sk);
        self.sign_inner(
            work,
            sk,
            pk,
            #[cfg(feature = "alloc")]
            None,
            msg,
            aux_rand,
            xof,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn sign_inner(
        &self,
        work: &mut Work,
        sk: &SecretKey,
        pk: PublicKey,
        #[cfg(feature = "alloc")] prepared: Option<&Verifier>,
        msg: &[u8],
        aux_rand: &[u8; 32],
        xof: NonceXof,
    ) -> Result<Signature> {
        let pk_bytes = pk.to_bytes();
        let mask = xof.expand_aux(aux_rand, &pk_bytes)?;

        // t = int_to_bytes(d, 66) XOR mask (raw 66-byte scalar, NOT typed encoding).
        let mut t = SecretBytes::zero();
        for ((dst, &d), &m) in t.iter_mut().zip(sk.scalar.iter()).zip(mask.iter()) {
            *dst = d ^ m;
        }

        let mut k_bytes = xof.expand_nonce(&t, &pk_bytes, msg)?;
        k_bytes[0] &= 1;
        // Strict range check: fail if k == 0 or k >= n (never reduce mod n).
        let k = Scalar::secret(&k_bytes)?;
        let r_point = self.generator_mul(work, &k)?;
        let r_bytes = PublicKey(r_point).to_bytes();

        let e32 = hash::challenge(&r_bytes, &pk_bytes, msg);
        let e_scalar = Scalar::from_be32(&e32);
        let s = Scalar::from_secret(&k).sum_in(self, sk.scalar(), Some(&e_scalar));

        // Self-verify before release while keeping `s` on the secret fixed-base path.
        #[cfg(feature = "alloc")]
        let rhs = match prepared {
            Some(v) => self.rhs_prepared_short(work, &v.table, &r_point, &e32)?,
            None => self.rhs_short(work, &pk.0, &r_point, &e32)?,
        };
        #[cfg(not(feature = "alloc"))]
        let rhs = self.rhs_short(work, &pk.0, &r_point, &e32)?;

        self.equation(work, s, rhs)?;
        Ok(Signature(encode_signature(&r_bytes, &s.to_bytes())))
    }

    /// Verify a `bip-schnorr-secp521r1` signature.
    pub fn verify(
        &self,
        work: &mut Work,
        pk: &PublicKey,
        msg: &[u8],
        signature: &Signature,
    ) -> Result<()> {
        let dec = decode_signature(&signature.0)?;
        let e32 = hash::challenge(&dec.r_typed, &pk.to_bytes(), msg);
        self.verify_short(work, &pk.0, &dec.x_r, dec.y_r_odd, &dec.s_raw, &e32)
    }

    /// Prepare a heap-allocated reusable [`Verifier`] for `pk`.
    #[cfg(feature = "alloc")]
    pub fn prepare_verifier(&self, work: &mut Work, pk: PublicKey) -> Verifier {
        let words = alloc::vec![0u64; VERIFIER_WORDS].into_boxed_slice();
        let table = self
            .prepare_key(work, words, &pk.0)
            .expect("validated public key and pinned VERIFIER_WORDS");
        Verifier { key: pk, table }
    }

    /// Verify a signature using a prepared [`Verifier`].
    #[cfg(feature = "alloc")]
    pub fn verify_prepared(
        &self,
        work: &mut Work,
        verifier: &Verifier,
        msg: &[u8],
        signature: &Signature,
    ) -> Result<()> {
        let dec = decode_signature(&signature.0)?;
        let e32 = hash::challenge(&dec.r_typed, &verifier.key.to_bytes(), msg);
        self.verify_prepared_short(
            work,
            &verifier.table,
            &dec.x_r,
            dec.y_r_odd,
            &dec.s_raw,
            &e32,
        )
    }

    /// Prepare a caller-owned [`PreparedKey`] into `words` (at least [`VERIFIER_WORDS`])
    /// without heap allocation (`no_std`).
    pub fn prepare_key_in<T: AsMut<[u64]>>(
        &self,
        work: &mut Work,
        words: T,
        pk: PublicKey,
    ) -> Result<PreparedKey<T>> {
        let table = self.prepare_key(work, words, &pk.0)?;
        Ok(PreparedKey { key: pk, table })
    }

    /// Verify a signature using a caller-owned [`PreparedKey`].
    pub fn verify_prepared_key<T: AsRef<[u64]>>(
        &self,
        work: &mut Work,
        verifier: &PreparedKey<T>,
        msg: &[u8],
        signature: &Signature,
    ) -> Result<()> {
        let dec = decode_signature(&signature.0)?;
        let e32 = hash::challenge(&dec.r_typed, &verifier.key.to_bytes(), msg);
        self.verify_prepared_short(
            work,
            &verifier.table,
            &dec.x_r,
            dec.y_r_odd,
            &dec.s_raw,
            &e32,
        )
    }

    /// Return `(sk + tweak) mod n` for a canonical raw 66-byte scalar `< n`.
    pub fn tweak_secret_key(&self, sk: &SecretKey, tweak: &[u8; 66]) -> Result<SecretKey> {
        let t = Scalar::parse(tweak)?;
        let sum = sk.scalar().sum_in(self, t, None);
        SecretKey::from_scalar_bytes(&sum.to_bytes())
    }

    /// Return `pk + tweak * G` for a canonical raw 66-byte scalar `< n`.
    pub fn tweak_public_key(
        &self,
        work: &mut Work,
        pk: PublicKey,
        tweak: &[u8; 66],
    ) -> Result<PublicKey> {
        let t = Scalar::parse(tweak)?;
        let out = self.tweak_point(work, pk.0, t)?;
        Ok(PublicKey(out))
    }
}
