//! Schnorr adaptor signatures. Anyone with a pre-signature and the
//! completed signature can recover the adaptor secret. Use a dedicated
//! secret, never a signing key or a wallet derivation scalar.
use super::{
    Error, PublicKey, Result, Scalar, Signature, SigningKey, Verifier, challenge, checked, draw,
    encode_expanded, parse_expanded, parse_signature,
};
use crate::{SecretBytes, backend};

/// A nonzero scalar intended to be revealed by completion.
pub struct AdaptorSecret(SigningKey);

impl AdaptorSecret {
    /// Import a dedicated nonzero canonical scalar.
    pub fn from_bytes(bytes: &[u8; 66]) -> Result<Self> {
        SigningKey::from_bytes(bytes).map(Self)
    }

    /// Public point to give to the signer.
    pub fn point(&self) -> PublicKey {
        self.0.public_key()
    }

    /// Export the secret, including after extraction.
    pub fn to_bytes(&self) -> SecretBytes<66> {
        self.0.to_bytes()
    }
}

/// A packed commitment and incomplete response. This type intentionally
/// has no implicit conversion to a Schnorr signature.
#[derive(Clone, Copy)]
pub struct PreSignature {
    r: PublicKey,
    z: Scalar,
}

impl SigningKey {
    /// Produce and self-verify a pre-signature bound to the adaptor point.
    pub fn pre_sign(&self, msg: &[u8], adaptor: PublicKey, aux: &[u8; 32]) -> Result<PreSignature> {
        let verifier = self.verifier();
        let key = verifier.key;
        let k = SecretBytes::new(
            draw(
                "schnorr/adaptor/nonce",
                &[
                    &*self.masked_secret(aux),
                    &key.to_bytes(),
                    &adaptor.to_bytes(),
                    msg,
                ],
            )
            .to_bytes(),
        );
        let nonce = super::generator_mul(&k).map_err(|_| Error::Scalar)?;
        let r = PublicKey::finite(backend::add(Some(nonce), adaptor.point())?)?;
        let pre = PreSignature {
            r,
            z: Scalar::from_secret(&k) + challenge(r, key, msg) * self.secret(),
        };
        pre.verify_with(verifier, msg, adaptor)?;
        Ok(pre)
    }
}

impl PreSignature {
    /// Require canonical encodings. Call [Self::verify] to check the equation.
    pub fn from_bytes(bytes: &[u8; 132]) -> Result<Self> {
        let (r, z) = parse_expanded(bytes)?;
        Ok(Self { r, z })
    }

    /// Encode the pre-signature with the original commitment parity.
    pub fn to_bytes(self) -> [u8; 132] {
        encode_expanded(self.r, self.z)
    }

    /// Verify zG = R - T + eP, excluding zero signing nonces.
    pub fn verify(&self, key: PublicKey, msg: &[u8], adaptor: PublicKey) -> Result<()> {
        self.verify_with(&Verifier::new(key), msg, adaptor)
    }

    fn verify_with(&self, verifier: &Verifier, msg: &[u8], adaptor: PublicKey) -> Result<()> {
        if self.r == adaptor {
            return Err(Error::Verification);
        }
        let base = backend::add(Some(self.r.point()), adaptor.negated()?.point())?
            .ok_or(Error::Verification)?;
        super::equation(self.z, verifier.rhs(base, self.r, msg)?)
    }

    /// Check the secret against the intended point and verify both equations.
    /// Publishing the result reveals the secret to pre-signature holders.
    pub fn adapt(
        &self,
        key: PublicKey,
        msg: &[u8],
        adaptor: PublicKey,
        secret: &AdaptorSecret,
    ) -> Result<Signature> {
        super::equation(secret.0.secret(), Some(adaptor.point()))?;
        self.verify(key, msg, adaptor)?;
        checked(&Verifier::new(key), msg, self.r, self.z + secret.0.secret())
    }

    /// Recover the secret from a verified completion with the same packed R.
    pub fn extract(
        &self,
        key: PublicKey,
        msg: &[u8],
        adaptor: PublicKey,
        signature: &Signature,
    ) -> Result<AdaptorSecret> {
        let (r, s) = parse_signature(signature)?;
        if r != self.r {
            return Err(Error::Verification);
        }
        self.verify(key, msg, adaptor)?;
        key.verify(msg, signature)?;
        let secret = AdaptorSecret(SigningKey::from_scalar(s - self.z)?);
        super::equation(secret.0.secret(), Some(adaptor.point()))?;
        Ok(secret)
    }
}

#[test]
fn reject_zero_nonce_even_when_equation_holds() {
    let key = SigningKey::from_bytes(&[1; 66]).unwrap();
    let p = key.public_key();
    let r = SigningKey::from_scalar(Scalar::ONE).unwrap().public_key();
    let pre = PreSignature {
        r,
        z: challenge(r, p, b"") * key.secret(),
    };
    assert_eq!(pre.verify(p, b"", r), Err(Error::Verification));
}
