//! Experimental Schnorr adaptor signatures over secp521r1.
//!
//! This module is opt-in (`feature = "adaptor"`) and is **not** standardized by
//! `bip-schnorr-secp521r1`. It uses `xSHA256` (zero Keccak dependency) with
//! domain tag `"secp521r1-schnorr/adaptor/nonce"`, 132-byte pre-signatures
//! (`R_typed[66] || z_raw[66]`), and completes to standard 131-byte
//! `bip-schnorr-secp521r1` signatures.
//!
//! Anyone holding both a pre-signature and its completed signature can recover
//! the [`AdaptorSecret`]. Always use a dedicated scalar, never a signing key or
//! HD derivation scalar.

#[cfg(feature = "std")]
use crate::backend;
use crate::backend::{Context, Scalar, SecretBytes, Work};
use crate::hash::{self, NonceXof};
use crate::wire::{decode_signature, encode_signature};
use crate::{Error, PublicKey, Result, SecretKey, Signature};

/// A dedicated nonzero scalar revealed when a [`PreSignature`] is completed.
pub struct AdaptorSecret(SecretKey);

impl AdaptorSecret {
    /// Import a 66-byte typed secret key (`0x10` or `0x14`).
    pub fn from_bytes(bytes: &[u8; 66]) -> Result<Self> {
        SecretKey::from_bytes(bytes).map(Self)
    }

    /// Import a raw 66-byte big-endian nonzero canonical scalar (`1 <= t < n`).
    pub fn from_scalar_bytes(bytes: &[u8; 66]) -> Result<Self> {
        SecretKey::from_scalar_bytes(bytes).map(Self)
    }

    /// Export as a 66-byte typed secret key (`0x10` or `0x14`).
    pub fn to_bytes(&self) -> SecretBytes<66> {
        self.0.to_bytes()
    }

    /// Export as a raw 66-byte big-endian scalar.
    pub fn to_scalar_bytes(&self) -> SecretBytes<66> {
        self.0.to_scalar_bytes()
    }

    /// Derive the public adaptor point `T = t*G` in a caller-owned context.
    pub fn point_in(&self, ctx: &Context<'_>, work: &mut Work) -> PublicKey {
        ctx.public_key(work, &self.0)
    }

    /// Derive the public adaptor point `T = t*G`.
    #[cfg(feature = "std")]
    pub fn point(&self) -> PublicKey {
        self.0.public_key()
    }
}

/// A 132-byte Schnorr adaptor pre-signature (`R_typed[66] || z_raw[66]`).
///
/// Intentionally has no implicit conversion to [`Signature`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PreSignature {
    r: PublicKey,
    z: Scalar,
}

impl core::fmt::Debug for PreSignature {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "PreSignature(")?;
        for b in self.to_bytes() {
            write!(f, "{b:02x}")?;
        }
        write!(f, ")")
    }
}

impl PreSignature {
    /// Encoded length in bytes (`66`-byte typed `R` + `66`-byte raw scalar `z`).
    pub const SIZE: usize = 132;

    /// Parse a 132-byte pre-signature in a caller-owned context.
    /// Call [`Context::verify_pre_signature`] to verify the adaptor equation.
    pub fn from_bytes_in(ctx: &Context<'_>, work: &mut Work, bytes: &[u8; 132]) -> Result<Self> {
        let r = ctx.parse_public_key(work, bytes[..66].try_into().unwrap())?;
        let z = Scalar::parse(bytes[66..].try_into().unwrap())?;
        Ok(Self { r, z })
    }

    /// Parse a 132-byte pre-signature (`R_typed[66] || z_raw[66]`).
    /// Call [`Self::verify`] to check the adaptor equation.
    #[cfg(feature = "std")]
    pub fn from_bytes(bytes: &[u8; 132]) -> Result<Self> {
        backend::with_global(|ctx, work| Self::from_bytes_in(ctx, work, bytes))
    }

    /// Encode as 132 bytes (`R_typed[66] || z_raw[66]`).
    pub fn to_bytes(self) -> [u8; 132] {
        let mut out = [0u8; 132];
        out[..66].copy_from_slice(&self.r.to_bytes());
        out[66..].copy_from_slice(&self.z.to_bytes());
        out
    }

    /// Return the adapted nonce commitment `R = k*G + T`.
    pub const fn commitment(self) -> PublicKey {
        self.r
    }

    /// Verify `z*G == (R - T) + e*P`, rejecting `R == T` (zero nonce).
    #[cfg(feature = "std")]
    pub fn verify(&self, key: PublicKey, msg: &[u8], adaptor: PublicKey) -> Result<()> {
        backend::with_global(|ctx, work| ctx.verify_pre_signature(work, key, msg, adaptor, self))
    }

    /// Complete the pre-signature with `secret`, checking `secret*G == adaptor`,
    /// `R != adaptor`, and verifying the completed 131-byte signature.
    ///
    /// Publishing the returned [`Signature`] reveals `secret` to anyone holding
    /// this pre-signature.
    #[cfg(feature = "std")]
    pub fn adapt(
        &self,
        key: PublicKey,
        msg: &[u8],
        adaptor: PublicKey,
        secret: &AdaptorSecret,
    ) -> Result<Signature> {
        backend::with_global(|ctx, work| {
            ctx.adapt_pre_signature(work, key, msg, adaptor, self, secret)
        })
    }

    /// Recover the [`AdaptorSecret`] from a verified completed signature with
    /// the same commitment `R`.
    #[cfg(feature = "std")]
    pub fn extract(
        &self,
        key: PublicKey,
        msg: &[u8],
        adaptor: PublicKey,
        signature: &Signature,
    ) -> Result<AdaptorSecret> {
        backend::with_global(|ctx, work| {
            ctx.extract_adaptor_secret(work, key, msg, adaptor, self, signature)
        })
    }
}

impl SecretKey {
    /// Produce and self-verify an adaptor pre-signature bound to `adaptor`
    /// using default `xSHA256` and explicit 32-byte auxiliary randomness.
    #[cfg(feature = "std")]
    pub fn pre_sign(
        &self,
        msg: &[u8],
        adaptor: PublicKey,
        aux_rand: &[u8; 32],
    ) -> Result<PreSignature> {
        self.pre_sign_with_xof(msg, adaptor, aux_rand, NonceXof::XSha256)
    }

    /// Produce and self-verify an adaptor pre-signature with a chosen [`NonceXof`].
    #[cfg(feature = "std")]
    pub fn pre_sign_with_xof(
        &self,
        msg: &[u8],
        adaptor: PublicKey,
        aux_rand: &[u8; 32],
        xof: NonceXof,
    ) -> Result<PreSignature> {
        let pk = self.public_key();
        let prepared = self.verifier.get();
        backend::with_global(|ctx, work| {
            ctx.pre_sign_inner(work, self, pk, prepared, msg, adaptor, aux_rand, xof)
        })
    }
}

impl Context<'_> {
    /// Produce and self-verify an adaptor pre-signature in a caller-owned context.
    pub fn pre_sign(
        &self,
        work: &mut Work,
        sk: &SecretKey,
        msg: &[u8],
        adaptor: PublicKey,
        aux_rand: &[u8; 32],
        xof: NonceXof,
    ) -> Result<PreSignature> {
        let pk = self.public_key(work, sk);
        self.pre_sign_inner(
            work,
            sk,
            pk,
            #[cfg(feature = "alloc")]
            None,
            msg,
            adaptor,
            aux_rand,
            xof,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn pre_sign_inner(
        &self,
        work: &mut Work,
        sk: &SecretKey,
        pk: PublicKey,
        #[cfg(feature = "alloc")] prepared: Option<&crate::Verifier>,
        msg: &[u8],
        adaptor: PublicKey,
        aux_rand: &[u8; 32],
        xof: NonceXof,
    ) -> Result<PreSignature> {
        let pk_bytes = pk.to_bytes();
        let adaptor_bytes = adaptor.to_bytes();
        let mask = xof.expand_aux(aux_rand, &pk_bytes)?;

        let mut t = SecretBytes::zero();
        for ((dst, &d), &m) in t.iter_mut().zip(sk.raw_scalar().iter()).zip(mask.iter()) {
            *dst = d ^ m;
        }

        let mut k_bytes = xof.expand_adaptor_nonce(&t, &pk_bytes, &adaptor_bytes, msg)?;
        k_bytes[0] &= 1;
        let k = Scalar::secret(&k_bytes)?;
        let nonce = self.generator_mul(work, &k)?;

        let r_point = self
            .add_points(work, Some(nonce), adaptor.point())?
            .ok_or(Error::Point)?;
        let r = PublicKey::from_point(r_point);
        if r == adaptor {
            return Err(Error::Verification);
        }

        let r_bytes = r.to_bytes();
        let e32 = hash::challenge(&r_bytes, &pk_bytes, msg);
        let e_scalar = Scalar::from_be32(&e32);
        let z = Scalar::from_secret(&k).sum_in(self, sk.scalar(), Some(&e_scalar));

        // Self-verify z*G == (R - T) + e*P keeping `z` on the secret fixed-base path.
        let base = self
            .add_points(work, Some(r_point), adaptor.negated().point())?
            .ok_or(Error::Verification)?;
        #[cfg(feature = "alloc")]
        let rhs = match prepared {
            Some(v) => self.rhs_prepared_short(work, v.key_table(), &base, &e32)?,
            None => self.rhs_short(work, &pk.point(), &base, &e32)?,
        };
        #[cfg(not(feature = "alloc"))]
        let rhs = self.rhs_short(work, &pk.point(), &base, &e32)?;

        self.equation(work, z, rhs)?;
        Ok(PreSignature { r, z })
    }

    /// Verify a [`PreSignature`] in a caller-owned context.
    ///
    /// Keeps `pre.z` on the constant-time fixed-base path so pre-signatures
    /// held privately prior to settlement do not leak via timing or cache side
    /// channels.
    pub fn verify_pre_signature(
        &self,
        work: &mut Work,
        key: PublicKey,
        msg: &[u8],
        adaptor: PublicKey,
        pre: &PreSignature,
    ) -> Result<()> {
        if pre.r == adaptor {
            return Err(Error::Verification);
        }
        let base = self
            .add_points(work, Some(pre.r.point()), adaptor.negated().point())?
            .ok_or(Error::Verification)?;
        let e32 = hash::challenge(&pre.r.to_bytes(), &key.to_bytes(), msg);
        let rhs = self.rhs_short(work, &key.point(), &base, &e32)?;
        self.equation(work, pre.z, rhs)
    }

    /// Complete a [`PreSignature`] into a standard 131-byte [`Signature`].
    pub fn adapt_pre_signature(
        &self,
        work: &mut Work,
        key: PublicKey,
        msg: &[u8],
        adaptor: PublicKey,
        pre: &PreSignature,
        secret: &AdaptorSecret,
    ) -> Result<Signature> {
        self.equation(work, secret.0.scalar(), Some(adaptor.point()))?;
        if pre.r == adaptor {
            return Err(Error::Verification);
        }
        let r_bytes = pre.r.to_bytes();
        let e32 = hash::challenge(&r_bytes, &key.to_bytes(), msg);
        let s = pre.z.sum_in(self, secret.0.scalar(), None);

        // Checking t*G == T, R != T, and s*G == R + e*P implies z*G == R - T + e*P
        // while keeping `s` on the secret fixed-base path until verified.
        let rhs = self.rhs_short(work, &key.point(), &pre.r.point(), &e32)?;
        self.equation(work, s, rhs)?;
        Ok(Signature(encode_signature(&r_bytes, &s.to_bytes())))
    }

    /// Extract the [`AdaptorSecret`] from a pre-signature and its completed signature.
    pub fn extract_adaptor_secret(
        &self,
        work: &mut Work,
        key: PublicKey,
        msg: &[u8],
        adaptor: PublicKey,
        pre: &PreSignature,
        signature: &Signature,
    ) -> Result<AdaptorSecret> {
        let dec = decode_signature(signature.as_bytes())?;
        if dec.r_typed != pre.r.to_bytes() {
            return Err(Error::Verification);
        }
        self.verify_pre_signature(work, key, msg, adaptor, pre)?;

        let s = Scalar::parse(&dec.s_raw)?;
        let e32 = hash::challenge(&dec.r_typed, &key.to_bytes(), msg);
        let rhs = self.rhs_short(work, &key.point(), &pre.r.point(), &e32)?;
        self.equation(work, s, rhs)?;

        let t = s.sub_in(self, pre.z);
        let secret = AdaptorSecret(SecretKey::from_scalar_bytes(&t.to_bytes())?);
        self.equation(work, secret.0.scalar(), Some(adaptor.point()))?;
        Ok(secret)
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    #[test]
    fn reject_zero_nonce_even_when_equation_holds() {
        let sk = SecretKey::from_scalar_bytes(&[1; 66]).unwrap();
        let pk = sk.public_key();
        let mut one = [0u8; 66];
        one[65] = 1;
        let r = SecretKey::from_scalar_bytes(&one).unwrap().public_key();
        let e32 = hash::challenge(&r.to_bytes(), &pk.to_bytes(), b"");
        let e = Scalar::from_be32(&e32);
        let z = backend::with_global(|ctx, _| e.mul_in(ctx, sk.scalar()));
        let pre = PreSignature { r, z };
        assert_eq!(pre.verify(pk, b"", r), Err(Error::Verification));
    }
}
