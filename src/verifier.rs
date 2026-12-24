//! Schnorr equations over a public commitment, key and challenge.
//! The possibly unreleased response always takes the secret fixed-base path.
use super::{PublicKey, Result, Signature, challenge, equation, parse_signature};
use crate::backend::{self, Point, Table};
use std::sync::OnceLock;

/// A reusable Schnorr verifier bound to one public key and draft.
/// Construct it with [PublicKey::prepare_verifier] or [super::SigningKey::prepare_verifier].
pub struct Verifier {
    pub(super) key: PublicKey,
    table: OnceLock<Box<Table>>,
}
impl Verifier {
    pub(super) fn new(key: PublicKey) -> Self {
        Self {
            key,
            table: OnceLock::new(),
        }
    }
    pub(super) fn prepare(&self) -> &Self {
        self.table
            .get_or_init(|| Box::new(backend::prepare(&self.key.point())));
        self
    }
    /// Check the same packed signature and equation as [PublicKey::verify].
    pub fn verify(&self, msg: &[u8], signature: &Signature) -> Result<()> {
        let (r, s) = parse_signature(signature)?;
        equation(s, self.rhs(r.point(), r, msg)?)
    }
    pub(super) fn rhs(&self, base: Point, r: PublicKey, msg: &[u8]) -> Result<Option<Point>> {
        backend::rhs(
            base,
            self.key.point(),
            challenge(r, self.key, msg),
            self.table.get().map(Box::as_ref),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Error, SigningKey, adaptor::AdaptorSecret};
    use crate::backend;
    #[test]
    fn prepared_multiples_match_direct_including_zero_and_cancellation() {
        use crate::Scalar;
        let p = SigningKey::from_bytes(&[1; 66]).unwrap().public_key();
        let table = backend::prepare(&p.point());
        let mut e = Scalar::ONE;
        for _ in 0..521 {
            assert_eq!(
                backend::rhs(p.point(), p.point(), e, Some(&table)),
                backend::rhs(p.point(), p.point(), e, None)
            );
            e += e;
        }
        assert_eq!(
            backend::rhs(p.point(), p.point(), Scalar::ZERO, Some(&table)),
            Ok(Some(p.point()))
        );
        assert_eq!(
            backend::rhs(p.point(), p.point(), -Scalar::ONE, Some(&table)),
            Ok(None)
        );
    }

    #[test]
    fn prepared_verification_keeps_the_same_checks() {
        let key = SigningKey::from_bytes(&[1; 66]).unwrap();
        let pk = key.public_key();
        let mut secret = [0; 66];
        secret[65] = 3;
        let t = AdaptorSecret::from_bytes(&secret).unwrap().point();
        let msg = b"prepared";
        let aux = [3; 32];
        let sig = key.sign(msg, &aux).unwrap();
        let pre = key.pre_sign(msg, t, &aux).unwrap();
        let verifier = key.prepare_verifier();
        assert!(std::ptr::eq(verifier, key.prepare_verifier()));
        assert_eq!(key.sign(msg, &aux).unwrap(), sig);
        assert_eq!(
            key.pre_sign(msg, t, &aux).unwrap().to_bytes(),
            pre.to_bytes()
        );
        let other = pk.negated().unwrap().prepare_verifier();
        assert_eq!(other.verify(msg, &sig), Err(Error::Verification));
        let standalone = pk.prepare_verifier();
        for v in [verifier, &standalone] {
            v.verify(msg, &sig).unwrap();
            assert!(v.verify(b"changed", &sig).is_err());
            for i in [0, 1, 65, 66, sig.len() - 1] {
                let mut changed = sig;
                changed[i] ^= 1;
                let expected = pk.verify(msg, &changed);
                assert!(expected.is_err());
                assert_eq!(v.verify(msg, &changed), expected);
            }
        }
    }
}
