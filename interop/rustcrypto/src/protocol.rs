use super::{Signature, VERSION, pack, restore};
use crate::{Error, Point, Result, Scalar, accepted, equation, generator_mul, wire};
use p521::{
    NonZeroScalar,
    elliptic_curve::{sec1::ToSec1Point, subtle::CtOption},
};
use std::sync::OnceLock;
use zeroize::Zeroizing;

pub mod adaptor;
pub mod batch;
pub mod hd;
pub mod musig2;
pub(crate) mod transcript;
mod verifier;
use transcript::{draw, expand, scalar};
pub use verifier::Verifier;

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

    /// Serialize in compressed SEC1 format for APIs outside protocol transcripts.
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
    pub fn verify(self, msg: &[u8], signature: &Signature) -> Result<()> {
        Verifier::new(self).verify(msg, signature)
    }

    /// Precompute public multiples for repeated verification under this key.
    /// The returned verifier owns the table. One-off verification needs no heap.
    #[must_use]
    pub fn prepare_verifier(self) -> Verifier {
        let verifier = Verifier::new(self);
        verifier.prepare();
        verifier
    }
}

fn parse_signature(bytes: &Signature) -> Result<(PublicKey, Scalar)> {
    parse_expanded(&restore(bytes).ok_or(Error::Point)?)
}

pub(crate) fn parse_expanded(bytes: &[u8; 132]) -> Result<(PublicKey, Scalar)> {
    let (r, s) = bytes.split_at(66);
    Ok((
        PublicKey::from_bytes(r.try_into().unwrap())?,
        scalar(s.try_into().unwrap())?,
    ))
}

fn challenge(r: PublicKey, key: PublicKey, msg: &[u8]) -> Scalar {
    transcript::challenge(&[&r.to_bytes(), &key.to_bytes(), msg])
}

fn encode_expanded(r: PublicKey, s: Scalar) -> [u8; 132] {
    let mut sig = [0; 132];
    sig[..66].copy_from_slice(&r.to_bytes());
    sig[66..].copy_from_slice(&s.to_bytes());
    sig
}

fn checked(verifier: &Verifier, msg: &[u8], r: PublicKey, s: Scalar) -> Result<Signature> {
    let sig = pack(&encode_expanded(r, s));
    verifier.verify(msg, &sig)?;
    Ok(sig)
}

/// A nonzero secret scalar. Never log its exported bytes.
pub struct SigningKey {
    secret: Zeroizing<NonZeroScalar>,
    public: OnceLock<Verifier>,
}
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
        Ok(Self {
            secret: d,
            public: OnceLock::new(),
        })
    }

    pub(crate) fn from_scalar(d: Scalar) -> Result<Self> {
        Self::checked_scalar(NonZeroScalar::new(d))
    }
    /// Export sensitive key material.
    pub fn to_bytes(&self) -> Zeroizing<[u8; 66]> {
        Zeroizing::new(self.secret().to_bytes().into())
    }
    pub(crate) fn secret(&self) -> Scalar {
        **self.secret
    }
    /// Return the full public key, deriving it once on first use.
    pub fn public_key(&self) -> PublicKey {
        self.verifier().key
    }

    /// Precompute public multiples once for subsequent signing and
    /// adaptor self-checks. Returns the same verifier on repeated calls.
    pub fn prepare_verifier(&self) -> &Verifier {
        self.verifier().prepare()
    }

    fn verifier(&self) -> &Verifier {
        self.public.get_or_init(|| {
            let key = PublicKey(p521::PublicKey::from_secret_scalar(&self.secret));
            #[cfg(p521_ct)]
            let key = ct_probe::public(key);
            Verifier::new(key)
        })
    }
    fn masked_secret(&self, aux: &[u8; 32]) -> Zeroizing<[u8; 66]> {
        let mut w = self.to_bytes();
        let mask = Zeroizing::new(expand::<66>("schnorr/aux", &[aux]));
        transcript::apply_aux_mask(&mut w, &mask);
        w
    }

    /// Sign with auxiliary randomness. Prefer fresh random bytes for every call.
    pub fn sign(&self, msg: &[u8], aux: &[u8; 32]) -> Result<Signature> {
        let verifier = self.verifier();
        let key = verifier.key;
        let w = self.masked_secret(aux);
        let k = Zeroizing::new(draw("schnorr/nonce", &[&*w, &key.to_bytes(), msg]));
        let r = PublicKey::finite(generator_mul(&k))?;
        checked(
            verifier,
            msg,
            r,
            *k + challenge(r, key, msg) * self.secret(),
        )
    }
}

#[test]
fn auxiliary_mask_uses_the_full_framed_request() {
    let key = SigningKey::from_bytes(&[1; 66]).unwrap();
    let aux = [7; 32];
    let input = key.masked_secret(&aux);
    let mask = expand::<66>("schnorr/aux", &[&aux]);
    let short = expand::<32>("schnorr/aux", &[&aux]);
    assert_ne!(&mask[..32], &short);
    assert_eq!(*input, std::array::from_fn(|i| 1 ^ mask[i]));
    for i in [0, 31] {
        let mut changed = aux;
        changed[i] ^= 1;
        assert_ne!(*input, *key.masked_secret(&changed));
    }
}

#[test]
fn public_key_is_lazy_and_bound_to_one_secret() {
    use hd::{Extended, HARDENED};
    let root = Extended::master(&[42; 32]).unwrap();
    let child = root.child(HARDENED).unwrap();
    // A hardened Extended path never needs either public key.
    assert!(root.key.public.get().is_none());
    assert!(child.key.public.get().is_none());
    let parent = root.key.public_key();
    assert_eq!(root.key.public.get().unwrap().key, parent);
    let sig = child.key.sign(b"child", &[0; 32]).unwrap();
    let expected = PublicKey::finite(Point::GENERATOR * child.key.secret()).unwrap();
    assert_eq!(child.key.public.get().unwrap().key, expected);
    assert_eq!(child.key.public_key(), expected);
    expected.verify(b"child", &sig).unwrap();
    assert_eq!(parent.verify(b"child", &sig), Err(Error::Verification));
}
