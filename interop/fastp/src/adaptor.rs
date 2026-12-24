//! Draft 4 Schnorr adaptor signatures. A pre-signature and its completion
//! reveal the dedicated adaptor secret. Never reuse a wallet key as one.
use super::{Extra, PublicKey, Secret, SigningKey, Work, signing, transcript, verify};

/// Dedicated nonzero secret intended for disclosure on completion.
pub struct AdaptorSecret(SigningKey);

impl AdaptorSecret {
    /// Strictly import the 66-byte secret.
    pub fn from_bytes(raw: &[u8]) -> Option<Self> {
        SigningKey::from_bytes(raw).map(Self)
    }

    /// The packed point to give to the pre-signer.
    pub fn point(&self, curve: &Extra<'_, 66>, work: &mut Work) -> Option<[u8; 66]> {
        self.0.public_key(curve, work)
    }

    /// Borrow the secret bytes, including after extraction.
    pub fn as_bytes(&self) -> &[u8; 66] {
        &self.0.scalar.0
    }
}

/// A packed commitment and a canonical incomplete response. Parsing alone
/// does not authenticate the pre-signature or the adaptor.
pub struct PreSignature([u8; 132]);

impl SigningKey {
    /// Pre-sign an arbitrary message with fresh auxiliary randomness.
    pub fn pre_sign(
        &self,
        curve: &Extra<'_, 66>,
        work: &mut Work,
        msg: &[u8],
        adaptor: &PublicKey<'_>,
        aux: &[u8; 32],
    ) -> Option<PreSignature> {
        let pk = self.public_key(curve, work)?;
        let masked = self.masked(aux);
        let k = transcript::secret_draw(
            b"schnorr/adaptor/nonce",
            &[&masked.0, &pk, adaptor.as_bytes(), msg],
        );
        // kG is public given R and T. The fixed-base path rejects k = 0.
        let kg = signing::packed(curve.secret_point(work, &k).ok()?);
        let nonce = PublicKey::parse(curve, work, &kg)?;
        let r = signing::packed(
            curve
                .public_add(work, &nonce.point, &adaptor.point)
                .ok()??,
        );
        let e = transcript::challenge(&r, &pk, msg);
        let mut z = Secret::zero();
        curve.scalar_sum(&mut z, &k, &self.scalar, Some(&e));
        let key = PublicKey::parse(curve, work, &pk)?;
        // Reconstruct R - T from the actual encoding before releasing z.
        check_pre(curve, work, &key, msg, adaptor, &r, &z)?;
        let mut pre = [0; 132];
        pre[..66].copy_from_slice(&r);
        pre[66..].copy_from_slice(&z.0);
        Some(PreSignature(pre))
    }
}

pub(super) fn negate(mut point: [u8; 66]) -> [u8; 66] {
    point[0] ^= 0x80;
    point
}

pub(super) fn same_commitment(pre: &[u8; 132], sig: &[u8; 132]) -> bool {
    pre[..66] == sig[..66]
}

fn check_pre(
    curve: &Extra<'_, 66>,
    work: &mut Work,
    key: &PublicKey<'_>,
    msg: &[u8],
    adaptor: &PublicKey<'_>,
    r: &[u8; 66],
    z: &Secret<66>,
) -> Option<()> {
    let commitment = PublicKey::parse(curve, work, r)?;
    let neg = negate(*adaptor.as_bytes());
    let neg = PublicKey::parse(curve, work, &neg)?;
    // R - T must be finite even if zG = eP.
    let u = curve
        .public_add(work, &commitment.point, &neg.point)
        .ok()??;
    let e = transcript::challenge(r, key.as_bytes(), msg);
    let rhs = curve.public_rhs(work, &key.point, &u, &e).ok()?;
    signing::response_matches(curve, work, rhs, z).then_some(())
}

impl PreSignature {
    /// Check the point and scalar encoding, preserving the commitment sign.
    pub fn parse(curve: &Extra<'_, 66>, work: &mut Work, raw: &[u8]) -> Option<Self> {
        let bytes: &[u8; 132] = raw.try_into().ok()?;
        PublicKey::parse(curve, work, &bytes[..66])?;
        if bytes[66..] >= transcript::ORDER[..] {
            return None;
        }
        Some(Self(*bytes))
    }

    /// Exact 132-byte draft 4 encoding.
    pub fn as_bytes(&self) -> &[u8; 132] {
        &self.0
    }

    fn r(&self) -> &[u8; 66] {
        self.0[..66].try_into().unwrap()
    }
    fn z(&self) -> Secret<66> {
        Secret(self.0[66..].try_into().unwrap())
    }

    /// Check zG = R - T + eP for the intended key, message and point.
    pub fn verify(
        &self,
        curve: &Extra<'_, 66>,
        work: &mut Work,
        key: &PublicKey<'_>,
        msg: &[u8],
        adaptor: &PublicKey<'_>,
    ) -> bool {
        check_pre(curve, work, key, msg, adaptor, self.r(), &self.z()).is_some()
    }

    /// Require the intended secret and both equations before release.
    pub fn adapt(
        &self,
        curve: &Extra<'_, 66>,
        work: &mut Work,
        key: &PublicKey<'_>,
        msg: &[u8],
        adaptor: &PublicKey<'_>,
        secret: &AdaptorSecret,
    ) -> Option<[u8; 132]> {
        if !signing::response_matches(curve, work, Some(adaptor.point), &secret.0.scalar)
            || !self.verify(curve, work, key, msg, adaptor)
        {
            return None;
        }
        let mut s = Secret::zero();
        curve.scalar_sum(&mut s, &self.z(), &secret.0.scalar, None);
        signing::checked(curve, work, key.as_bytes(), msg, self.r(), &s)
    }

    /// Extract only from a verified completion with exactly the same R.
    /// Confirm the recovered secret matches the original adaptor point.
    pub fn extract(
        &self,
        curve: &Extra<'_, 66>,
        work: &mut Work,
        key: &PublicKey<'_>,
        msg: &[u8],
        adaptor: &PublicKey<'_>,
        sig: &[u8],
    ) -> Option<AdaptorSecret> {
        let sig: &[u8; 132] = sig.try_into().ok()?;
        if !same_commitment(&self.0, sig)
            || !self.verify(curve, work, key, msg, adaptor)
            || !verify(curve, work, key.as_bytes(), msg, sig)
        {
            return None;
        }
        let mut minus_one = transcript::ORDER;
        minus_one[65] -= 1;
        let mut t = Secret::zero();
        let s = Secret(sig[66..].try_into().unwrap());
        curve.scalar_sum(&mut t, &s, &self.z(), Some(&minus_one));
        if !signing::response_matches(curve, work, Some(adaptor.point), &t) {
            return None;
        }
        AdaptorSecret::from_bytes(&t.0)
    }
}
