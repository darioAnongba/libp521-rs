//! Experimental ordered MuSig2 multi-signatures over secp521r1.
//!
//! This module is opt-in (`feature = "musig2"`, requires `alloc` + `tiny-keccak`)
//! and is **not** standardized by `bip-schnorr-secp521r1`. Transcripts use
//! `libp521/v6` framed SHAKE256 for key aggregation, nonce generation, and
//! binding coefficients, typed `0x08..=0x0B` point encodings throughout, and
//! the `bip-schnorr-secp521r1` tagged SHA-256 challenge hash, producing standard
//! 131-byte [`Signature`]s.
//!
//! Prefer [`Roster::start`] when the message is known. Use [`Roster::preprocess`]
//! before the message or [`Reservation::new`] before the roster. Authenticate the
//! roster, aggregate key, and message before signing. Never fork or snapshot a
//! live reservation or session.

#[cfg(feature = "std")]
use crate::backend;
use crate::backend::{Context, Point, Scalar, SecretBytes, Work};
use crate::hash::{self, framed_shake256};
use crate::wire::encode_signature;
use crate::{Error, PublicKey, Result, SecretKey, Signature, Verifier};
use alloc::collections::BTreeSet;
use alloc::vec::Vec;

#[cfg(feature = "std")]
use std::sync::OnceLock;

/// Ordered signer list with fixed key-aggregation weights.
pub struct Roster {
    members: Vec<(PublicKey, Scalar)>,
    list: [u8; 64],
    aggregate: PublicKey,
    tweak: Scalar,
    #[cfg(feature = "std")]
    verifier: OnceLock<Verifier>,
}

/// Two fresh nonces bound to a signer before the roster is known.
/// Dropping the handle abandons both nonces.
///
/// ```compile_fail,E0382
/// # #[cfg(feature = "std")]
/// # {
/// use secp521r1::musig2::{Reservation, Roster};
/// fn reuse(pair: Reservation<'_>, roster: &Roster) {
///     let _ = pair.claim(roster);
///     let _ = pair.claim(roster);
/// }
/// # }
/// ```
pub struct Reservation<'a> {
    signer: &'a SecretKey,
    signer_pk: PublicKey,
    secret: [SecretBytes<66>; 2],
    public: [u8; 132],
}

/// Roster is fixed. Bind the message once before signing.
pub struct Pending<'a> {
    roster: &'a Roster,
    index: usize,
    pair: Reservation<'a>,
}

/// One message-bound signing attempt. Neither cloneable nor serializable.
pub struct Session<'a> {
    pending: Pending<'a>,
    msg: [u8; 32],
}

#[cfg(feature = "std")]
fn entropy() -> Result<SecretBytes<32>> {
    let mut fresh = SecretBytes::new([0; 32]);
    getrandom::fill(&mut *fresh).map_err(|_| Error::Random)?;
    #[cfg(secp521r1_ct)]
    ct_probe::secret(&mut *fresh);
    Ok(fresh)
}

impl<'a> Reservation<'a> {
    /// Draw fresh OS randomness for a single early reservation.
    #[cfg(feature = "std")]
    pub fn new(signer: &'a SecretKey) -> Result<Self> {
        let fresh = entropy()?;
        Self::new_with_entropy(signer, &fresh)
    }

    /// Derive an early reservation from caller-supplied 32-byte fresh randomness.
    #[cfg(feature = "std")]
    pub fn new_with_entropy(signer: &'a SecretKey, fresh: &[u8; 32]) -> Result<Self> {
        let pk = signer.public_key();
        backend::with_global(|ctx, work| Self::early_in(ctx, work, signer, pk, fresh))
    }

    /// Derive an early reservation in a caller-owned context.
    pub fn early_in(
        ctx: &Context<'_>,
        work: &mut Work,
        signer: &'a SecretKey,
        signer_pk: PublicKey,
        fresh: &[u8; 32],
    ) -> Result<Self> {
        let raw_sk = signer.to_scalar_bytes();
        let pk_bytes = signer_pk.to_bytes();
        Self::derive_in(
            ctx,
            work,
            signer,
            signer_pk,
            ["musig/early/nonce1", "musig/early/nonce2"],
            &[fresh, &*raw_sk, &pk_bytes],
        )
    }

    fn derive_in(
        ctx: &Context<'_>,
        work: &mut Work,
        signer: &'a SecretKey,
        signer_pk: PublicKey,
        tags: [&str; 2],
        parts: &[&[u8]],
    ) -> Result<Self> {
        let secret =
            tags.map(|tag| SecretBytes::new(framed_shake256::draw_scalar(tag, parts).to_bytes()));
        let mut public = [0u8; 132];
        for (chunk, k) in public.as_chunks_mut::<66>().0.iter_mut().zip(secret.iter()) {
            let point = ctx.generator_mul(work, k)?;
            chunk.copy_from_slice(&PublicKey::from_point(point).to_bytes());
        }
        Ok(Self {
            signer,
            signer_pk,
            secret,
            public,
        })
    }

    /// The public nonce pair (`R1_typed || R2_typed`, 132 bytes) may be shared
    /// before the roster is available.
    pub fn public_nonce(&self) -> [u8; 132] {
        self.public
    }

    /// Consume the reservation even if the signer is absent from the roster.
    pub fn claim(self, roster: &'a Roster) -> Result<Pending<'a>> {
        let index = roster.index(self.signer_pk)?;
        Ok(Pending {
            roster,
            index,
            pair: self,
        })
    }
}

impl<'a> Pending<'a> {
    /// Send this nonce pair to peers before the message is available.
    pub fn public_nonce(&self) -> [u8; 132] {
        self.pair.public_nonce()
    }

    /// Fix the 32-byte message without recomputing the announced pair.
    pub fn bind(self, msg: [u8; 32]) -> Session<'a> {
        Session { pending: self, msg }
    }
}

impl Roster {
    /// Aggregate two or more distinct keys in the supplied order.
    #[cfg(feature = "std")]
    pub fn new(keys: &[PublicKey]) -> Result<Self> {
        backend::with_global(|ctx, work| Self::new_in(ctx, work, keys))
    }

    /// Aggregate two or more distinct keys in a caller-owned context.
    pub fn new_in(ctx: &Context<'_>, work: &mut Work, keys: &[PublicKey]) -> Result<Self> {
        if keys.len() < 2 {
            return Err(Error::Session);
        }
        let mut seen = BTreeSet::new();
        let mut encoded = Vec::with_capacity(keys.len() * 66);
        for key in keys {
            let bytes = key.to_bytes();
            if !seen.insert(bytes) {
                return Err(Error::Session);
            }
            encoded.extend_from_slice(&bytes);
        }
        let list = framed_shake256::expand::<64>("musig/list", &[&encoded]);
        let mut members = Vec::with_capacity(keys.len());
        let mut sum = None;
        for (i, &key) in keys.iter().enumerate() {
            // The second weight is always 1 (MuSig2* optimization).
            if i == 1 {
                sum = ctx.add_points(work, sum, key.point())?;
                members.push((key, Scalar::ONE));
                continue;
            }
            let a = framed_shake256::draw_scalar("musig/weight", &[&list, &key.to_bytes()]);
            if a == Scalar::ZERO {
                return Err(Error::Scalar);
            }
            sum = ctx.linear_point(work, sum, key.point(), a)?;
            members.push((key, a));
        }
        let aggregate = PublicKey::from_point(sum.ok_or(Error::Point)?);
        Ok(Self {
            members,
            list,
            aggregate,
            tweak: Scalar::ZERO,
            #[cfg(feature = "std")]
            verifier: OnceLock::new(),
        })
    }

    /// Aggregate in lexicographic typed-byte order. Nonces and shares must
    /// follow the resulting order returned by [`Self::signing_keys`].
    #[cfg(feature = "std")]
    pub fn sorted(keys: &[PublicKey]) -> Result<Self> {
        let mut ordered = keys.to_vec();
        ordered.sort_by_cached_key(|key| key.to_bytes());
        Self::new(&ordered)
    }

    /// Individual signing keys in protocol order, unaffected by tweaks.
    pub fn signing_keys(&self) -> impl ExactSizeIterator<Item = PublicKey> + '_ {
        self.members.iter().map(|m| m.0)
    }

    /// Append canonical additive tweaks in order. Even an intermediate infinity
    /// is rejected. Authenticate the resulting aggregate key before signing.
    #[cfg(feature = "std")]
    pub fn with_tweaks(self, tweaks: &[[u8; 66]]) -> Result<Self> {
        backend::with_global(|ctx, work| self.with_tweaks_in(ctx, work, tweaks))
    }

    /// Append canonical additive tweaks in a caller-owned context.
    pub fn with_tweaks_in(
        mut self,
        ctx: &Context<'_>,
        work: &mut Work,
        tweaks: &[[u8; 66]],
    ) -> Result<Self> {
        for bytes in tweaks {
            let t = Scalar::parse(bytes)?;
            let next = ctx.tweak_point(work, self.aggregate.point(), t)?;
            self.aggregate = PublicKey::from_point(next);
            self.tweak = self.tweak.sum_in(ctx, t, None);
            #[cfg(feature = "std")]
            {
                self.verifier = OnceLock::new();
            }
        }
        Ok(self)
    }

    /// Aggregate verification key for the final signature.
    pub const fn public_key(&self) -> PublicKey {
        self.aggregate
    }

    /// Precompute the aggregate key's verification table for repeated final
    /// signature checks. Applying a tweak discards any previous table.
    #[cfg(feature = "std")]
    pub fn prepare_verifier(&self) -> &Verifier {
        self.verifier
            .get_or_init(|| self.aggregate.prepare_verifier())
    }

    /// Generate fresh nonces with OS randomness for a known 32-byte message.
    /// Never restore a live session from a snapshot or duplicate across a fork.
    #[cfg(feature = "std")]
    pub fn start<'a>(&'a self, signer: &'a SecretKey, msg: [u8; 32]) -> Result<Session<'a>> {
        let fresh = entropy()?;
        self.start_with_entropy(signer, msg, &fresh)
    }

    /// Start a message-bound session with caller-supplied fresh randomness.
    #[cfg(feature = "std")]
    pub fn start_with_entropy<'a>(
        &'a self,
        signer: &'a SecretKey,
        msg: [u8; 32],
        fresh: &[u8; 32],
    ) -> Result<Session<'a>> {
        let pk = signer.public_key();
        let pending = backend::with_global(|ctx, work| {
            self.prepare_in(ctx, work, signer, pk, Some(&msg), fresh)
        })?;
        Ok(pending.bind(msg))
    }

    /// Reserve fresh nonces for this roster before the message is known.
    #[cfg(feature = "std")]
    pub fn preprocess<'a>(&'a self, signer: &'a SecretKey) -> Result<Pending<'a>> {
        let fresh = entropy()?;
        self.preprocess_with_entropy(signer, &fresh)
    }

    /// Preprocess nonces for this roster with caller-supplied fresh randomness.
    #[cfg(feature = "std")]
    pub fn preprocess_with_entropy<'a>(
        &'a self,
        signer: &'a SecretKey,
        fresh: &[u8; 32],
    ) -> Result<Pending<'a>> {
        let pk = signer.public_key();
        backend::with_global(|ctx, work| self.prepare_in(ctx, work, signer, pk, None, fresh))
    }

    /// Derive roster-bound nonces in a caller-owned context.
    pub fn prepare_in<'a>(
        &'a self,
        ctx: &Context<'_>,
        work: &mut Work,
        signer: &'a SecretKey,
        signer_pk: PublicKey,
        msg: Option<&[u8; 32]>,
        fresh: &[u8; 32],
    ) -> Result<Pending<'a>> {
        let index = self.index(signer_pk)?;
        let raw_sk = signer.to_scalar_bytes();
        let pk_bytes = signer_pk.to_bytes();
        let q_bytes = self.aggregate.to_bytes();
        let pair = match msg {
            Some(m) => Reservation::derive_in(
                ctx,
                work,
                signer,
                signer_pk,
                ["musig/nonce1", "musig/nonce2"],
                &[fresh, &*raw_sk, &pk_bytes, &self.list, &q_bytes, m],
            )?,
            None => Reservation::derive_in(
                ctx,
                work,
                signer,
                signer_pk,
                ["musig/pre/nonce1", "musig/pre/nonce2"],
                &[fresh, &*raw_sk, &pk_bytes, &self.list, &q_bytes],
            )?,
        };
        Ok(Pending {
            roster: self,
            index,
            pair,
        })
    }

    fn index(&self, key: PublicKey) -> Result<usize> {
        self.members
            .iter()
            .position(|m| m.0 == key)
            .ok_or(Error::Session)
    }

    /// Verify one partial signature against the complete nonce list, using its
    /// zero-based roster index.
    #[cfg(feature = "std")]
    pub fn verify_share(
        &self,
        msg: &[u8; 32],
        pairs: &[[u8; 132]],
        index: usize,
        share: &[u8; 66],
    ) -> Result<()> {
        backend::with_global(|ctx, work| self.verify_share_in(ctx, work, msg, pairs, index, share))
    }

    /// Verify one partial signature in a caller-owned context.
    pub fn verify_share_in(
        &self,
        ctx: &Context<'_>,
        work: &mut Work,
        msg: &[u8; 32],
        pairs: &[[u8; 132]],
        index: usize,
        share: &[u8; 66],
    ) -> Result<()> {
        if index >= self.members.len() {
            return Err(Error::Session);
        }
        let s = Scalar::parse(share)?;
        Round::new_in(ctx, work, self, msg, pairs)?.verify_in(ctx, work, self, index, s)
    }

    /// Verify every partial signature in roster order and produce the verified
    /// 131-byte `bip-schnorr-secp521r1` [`Signature`].
    #[cfg(feature = "std")]
    pub fn combine(
        &self,
        msg: &[u8; 32],
        pairs: &[[u8; 132]],
        shares: &[[u8; 66]],
    ) -> Result<Signature> {
        backend::with_global(|ctx, work| {
            self.combine_inner(ctx, work, self.verifier.get(), msg, pairs, shares)
        })
    }

    /// Verify every partial signature and combine in a caller-owned context.
    pub fn combine_in(
        &self,
        ctx: &Context<'_>,
        work: &mut Work,
        msg: &[u8; 32],
        pairs: &[[u8; 132]],
        shares: &[[u8; 66]],
    ) -> Result<Signature> {
        self.combine_inner(ctx, work, None, msg, pairs, shares)
    }

    fn combine_inner(
        &self,
        ctx: &Context<'_>,
        work: &mut Work,
        prepared: Option<&Verifier>,
        msg: &[u8; 32],
        pairs: &[[u8; 132]],
        shares: &[[u8; 66]],
    ) -> Result<Signature> {
        if shares.len() != self.members.len() {
            return Err(Error::Session);
        }
        let round = Round::new_in(ctx, work, self, msg, pairs)?;
        let mut sum = Scalar::ZERO;
        for (i, share) in shares.iter().enumerate() {
            let s = Scalar::parse(share)?;
            round.verify_in(ctx, work, self, i, s)?;
            sum = sum.sum_in(ctx, s, None);
        }
        let s_final = sum.sum_in(ctx, self.tweak, Some(&round.e_scalar));
        let rhs = match prepared {
            Some(v) => ctx.rhs_prepared_short(work, v.key_table(), &round.r.point(), &round.e32)?,
            None => ctx.rhs_short(work, &self.aggregate.point(), &round.r.point(), &round.e32)?,
        };
        ctx.equation(work, s_final, rhs)?;
        Ok(Signature(encode_signature(
            &round.r.to_bytes(),
            &s_final.to_bytes(),
        )))
    }
}

struct Round {
    pairs: Vec<(Point, Point)>,
    b: Scalar,
    r: PublicKey,
    e32: [u8; 32],
    e_scalar: Scalar,
}

impl Round {
    fn new_in(
        ctx: &Context<'_>,
        work: &mut Work,
        roster: &Roster,
        msg: &[u8; 32],
        encoded: &[[u8; 132]],
    ) -> Result<Self> {
        if encoded.len() != roster.members.len() {
            return Err(Error::Session);
        }
        let mut seen = BTreeSet::new();
        let mut pairs = Vec::with_capacity(encoded.len());
        let (mut u, mut v) = (None, None);
        for pair in encoded {
            if !seen.insert(pair) {
                return Err(Error::Session);
            }
            let x = ctx
                .parse_public_key(work, pair[..66].try_into().unwrap())?
                .point();
            let y = ctx
                .parse_public_key(work, pair[66..].try_into().unwrap())?
                .point();
            u = ctx.add_points(work, u, x)?;
            v = ctx.add_points(work, v, y)?;
            pairs.push((x, y));
        }
        let u_pk = PublicKey::from_point(u.ok_or(Error::Point)?);
        let v_pk = PublicKey::from_point(v.ok_or(Error::Point)?);
        let b = framed_shake256::draw_scalar(
            "musig/binding",
            &[
                &u_pk.to_bytes(),
                &v_pk.to_bytes(),
                &roster.aggregate.to_bytes(),
                msg,
            ],
        );
        let r_point = ctx
            .linear_point(work, Some(u_pk.point()), v_pk.point(), b)?
            .ok_or(Error::Point)?;
        let r = PublicKey::from_point(r_point);
        let e32 = hash::challenge(&r.to_bytes(), &roster.aggregate.to_bytes(), msg);
        let e_scalar = Scalar::from_be32(&e32);
        Ok(Self {
            pairs,
            b,
            r,
            e32,
            e_scalar,
        })
    }

    fn verify_in(
        &self,
        ctx: &Context<'_>,
        work: &mut Work,
        roster: &Roster,
        i: usize,
        s: Scalar,
    ) -> Result<()> {
        let (u, v) = self.pairs[i];
        let (p, a) = roster.members[i];
        let nonce = ctx.linear_point(work, Some(u), v, self.b)?;
        let ea = self.e_scalar.mul_in(ctx, a);
        let rhs = ctx.linear_point(work, nonce, p.point(), ea)?;
        ctx.equation(work, s, rhs)
    }
}

impl Session<'_> {
    /// Send this 132-byte nonce pair to the other signers.
    pub fn public_nonce(&self) -> [u8; 132] {
        self.pending.public_nonce()
    }

    /// Produce and self-verify this participant's 66-byte partial signature.
    /// Consumes the session even on failure.
    ///
    /// ```compile_fail,E0382
    /// # #[cfg(feature = "std")]
    /// # {
    /// use secp521r1::musig2::Session;
    /// fn reuse(s: Session<'_>) {
    ///     let _ = s.sign(&[]);
    ///     let _ = s.sign(&[]);
    /// }
    /// # }
    /// ```
    #[cfg(feature = "std")]
    pub fn sign(self, pairs: &[[u8; 132]]) -> Result<[u8; 66]> {
        backend::with_global(|ctx, work| self.sign_in(ctx, work, pairs))
    }

    /// Produce and self-verify this participant's partial signature in a
    /// caller-owned context. Consumes the session even on failure.
    pub fn sign_in(
        self,
        ctx: &Context<'_>,
        work: &mut Work,
        pairs: &[[u8; 132]],
    ) -> Result<[u8; 66]> {
        let Pending {
            roster,
            index,
            pair,
        } = self.pending;
        if pairs.get(index) != Some(&pair.public) {
            return Err(Error::Session);
        }
        let round = Round::new_in(ctx, work, roster, &self.msg, pairs)?;
        let k1 = Scalar::from_secret(&pair.secret[0]);
        let k2 = Scalar::from_secret(&pair.secret[1]);
        let ea = round.e_scalar.mul_in(ctx, roster.members[index].1);
        let k_bound = k1.sum_in(ctx, k2, Some(&round.b));
        let s = k_bound.sum_in(ctx, pair.signer.scalar(), Some(&ea));
        round.verify_in(ctx, work, roster, index, s)?;
        Ok(s.to_bytes())
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    #[test]
    fn reject_intermediate_infinity() {
        let keys = [3u8, 5].map(|n| {
            let mut b = [0u8; 66];
            b[65] = n;
            SecretKey::from_scalar_bytes(&b).unwrap().public_key()
        });
        let roster = Roster::new(&keys).unwrap();
        let offset = backend::with_global(|ctx, _| {
            let s3 = Scalar({
                let mut b = [0; 66];
                b[65] = 3;
                b
            });
            let s5 = Scalar({
                let mut b = [0; 66];
                b[65] = 5;
                b
            });
            let sum = roster.members[0].1.mul_in(ctx, s3).sum_in(ctx, s5, None);
            Scalar::ZERO.sub_in(ctx, sum)
        });
        let tweaks = [offset.to_bytes(), Scalar::ONE.to_bytes()];
        assert!(matches!(roster.with_tweaks(&tweaks), Err(Error::Point)));
    }
}
