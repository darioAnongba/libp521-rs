//! Experimental libp521/v4 wallet primitives for synthetic keys only.
//! Use [hd::Extended] to derive keys, [SigningKey] for Schnorr and
//! [musig2::Roster] for ordered MuSig2 sessions.
#![cfg_attr(doctest, doc = include_str!("../README.md"))]
#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod adaptor;
pub mod batch;
pub mod compact;
pub mod hd;
pub mod musig2;
mod transcript;
mod wire;

use p521::{
    NonZeroScalar, ProjectivePoint as Point, Scalar,
    elliptic_curve::{
        Group,
        sec1::ToSec1Point,
        subtle::{Choice, ConstantTimeEq, CtOption},
    },
};
use transcript::{draw, expand, scalar};
use zeroize::Zeroizing;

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
        write!(f, "P-521 draft 4 error: {self:?}")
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

/// A finite public key, including its original sign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublicKey(p521::PublicKey);

impl PublicKey {
    /// Decode a packed point. All-zero bytes encode a finite point.
    pub fn from_bytes(bytes: &[u8; 66]) -> Result<Self> {
        let sec = wire::compressed(bytes).ok_or(Error::Point)?;
        Self::from_compressed(&sec)
    }

    /// Parse a 67-byte compressed SEC1 point. Never infer the wallet profile.
    pub fn from_compressed(sec: &[u8; 67]) -> Result<Self> {
        let packed = wire::packed(sec).ok_or(Error::Point)?;
        let point = Self(p521::PublicKey::from_sec1_bytes(sec).map_err(|_| Error::Point)?);
        // Fail closed if decompression ever disagrees with canonical Y.
        if point.to_bytes() != packed {
            return Err(Error::Point);
        }
        Ok(point)
    }

    /// Serialize in compressed SEC1 format for APIs outside draft 4 transcripts.
    pub fn to_compressed(self) -> [u8; 67] {
        wire::compressed(&self.to_bytes()).expect("canonical packed point")
    }

    /// Encode parity from the canonical, uncompressed Y coordinate.
    pub fn to_bytes(self) -> [u8; 66] {
        let sec = self.0.to_sec1_point(false);
        let mut out = [0; 66];
        out.copy_from_slice(&sec.as_bytes()[1..67]);
        out[0] |= (sec.as_bytes()[132] & 1) << 7;
        out
    }
    fn point(self) -> Point {
        self.0.to_projective()
    }
    fn finite(p: Point) -> Result<Self> {
        let affine = p.to_affine();
        // Only the normalized public commitment/key, never projective Z.
        #[cfg(p521_ct)]
        let affine = ct_probe::public(affine);
        p521::PublicKey::from_affine(affine)
            .map(Self)
            .map_err(|_| Error::Point)
    }
    /// Verify a packed Schnorr signature on arbitrary message bytes.
    pub fn verify(self, msg: &[u8], signature: &[u8; 132]) -> Result<()> {
        let (r, s) = parse_signature(signature)?;
        equation(
            generator_mul(&s),
            r.point() + self.point() * challenge(r, self, msg),
        )
    }
}

fn parse_signature(bytes: &[u8; 132]) -> Result<(PublicKey, Scalar)> {
    let (r, s) = bytes.split_at(66);
    Ok((
        PublicKey::from_bytes(r.try_into().unwrap())?,
        scalar(s.try_into().unwrap())?,
    ))
}

fn challenge(r: PublicKey, key: PublicKey, msg: &[u8]) -> Scalar {
    draw("schnorr/challenge", &[&r.to_bytes(), &key.to_bytes(), msg])
}

fn encode_signature(r: PublicKey, s: Scalar) -> [u8; 132] {
    let mut sig = [0; 132];
    sig[..66].copy_from_slice(&r.to_bytes());
    sig[66..].copy_from_slice(&s.to_bytes());
    sig
}

fn checked(key: PublicKey, msg: &[u8], r: PublicKey, s: Scalar) -> Result<[u8; 132]> {
    let sig = encode_signature(r, s);
    key.verify(msg, &sig)?;
    Ok(sig)
}

/// A nonzero secret scalar. Never log its exported bytes.
pub struct SigningKey(Zeroizing<NonZeroScalar>);
impl SigningKey {
    /// Draw one private scalar from OS randomness. An invalid draw fails
    /// instead of looping on a potentially broken source.
    pub fn generate() -> Result<Self> {
        let mut bytes = Zeroizing::new([0u8; 66]);
        getrandom::fill(&mut *bytes).map_err(|_| Error::Random)?;
        #[cfg(p521_ct)]
        ct_probe::secret(&mut *bytes);
        bytes[0] &= 1;
        Self::from_bytes(&bytes)
    }

    /// Parse a canonical big-endian scalar.
    pub fn from_bytes(bytes: &[u8; 66]) -> Result<Self> {
        Self::checked_scalar(NonZeroScalar::from_repr((*bytes).into()))
    }

    // Combine canonicality and nonzero checks before a single validity exit.
    fn checked_scalar(value: CtOption<NonZeroScalar>) -> Result<Self> {
        let valid = value.is_some();
        let d = Zeroizing::new(value.unwrap_or(NonZeroScalar::new(Scalar::ONE).unwrap()));
        if !accepted(valid) {
            return Err(Error::Scalar);
        }
        Ok(Self(d))
    }

    fn from_scalar(d: Scalar) -> Result<Self> {
        Self::checked_scalar(NonZeroScalar::new(d))
    }
    /// Export sensitive key material.
    pub fn to_bytes(&self) -> Zeroizing<[u8; 66]> {
        Zeroizing::new(self.secret().to_bytes().into())
    }
    fn secret(&self) -> Scalar {
        **self.0
    }
    /// Return the full public key.
    pub fn public_key(&self) -> PublicKey {
        let key = PublicKey(p521::PublicKey::from_secret_scalar(&self.0));
        #[cfg(p521_ct)]
        let key = ct_probe::public(key);
        key
    }
    fn masked_secret(&self, aux: &[u8; 32]) -> Zeroizing<[u8; 66]> {
        let mut w = self.to_bytes();
        let mask = Zeroizing::new(expand::<66>("schnorr/aux", &[aux]));
        for (byte, mask) in w.iter_mut().zip(mask.iter()) {
            *byte ^= mask;
        }
        w
    }

    /// Sign with auxiliary randomness. Prefer fresh random bytes for every call.
    pub fn sign(&self, msg: &[u8], aux: &[u8; 32]) -> Result<[u8; 132]> {
        let key = self.public_key();
        let w = self.masked_secret(aux);
        let k = Zeroizing::new(draw("schnorr/nonce", &[&*w, &key.to_bytes(), msg]));
        let r = PublicKey::finite(generator_mul(&k))?;
        checked(key, msg, r, *k + challenge(r, key, msg) * self.secret())
    }
}

#[test]
fn generator_table_matches_variable_base() {
    for row in include_str!("../tests/vectors/wire.txt").lines() {
        let bytes = hex::decode(row.split_whitespace().next().unwrap()).unwrap();
        let s = transcript::reduce(&bytes.try_into().unwrap());
        assert_eq!(generator_mul(&s), Point::GENERATOR * s);
    }
    // Large runs of carries, alternating signs and every individual bit.
    for b in [0x07, 0x08, 0x78, 0x87, 0x88, 0xff] {
        let s = transcript::reduce(&[b; 66]);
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
