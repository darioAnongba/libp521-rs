//! Ordered MuSig2 with single-use nonces. Prefer [Roster::start] when
//! the message is known. Use [Roster::preprocess] before the message
//! or [Reservation::new] before the roster. Authenticate the roster,
//! aggregate key and message before signing. Never fork or snapshot a
//! live reservation or session.
use super::{
    Error, Point, PublicKey, Result, Scalar, SigningKey, Verifier, challenge, checked,
    transcript::{draw, expand, scalar},
};
use crate::{SecretBytes, backend};

/// Ordered signer list with fixed weights.
pub struct Roster {
    members: Vec<(PublicKey, Scalar)>,
    list: [u8; 64],
    verifier: Verifier,
    tweak: Scalar,
}

/// Two fresh nonces bound to a signer before the roster is known.
/// Dropping the handle abandons both nonces.
///
/// ```compile_fail,E0382
/// use p521_bitcoin::musig2::{Reservation, Roster};
/// fn reuse(pair: Reservation<'_>, roster: &Roster) {
///     let _ = pair.claim(roster);
///     let _ = pair.claim(roster);
/// }
/// ```
pub struct Reservation<'a> {
    signer: &'a SigningKey,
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

fn entropy() -> Result<SecretBytes<32>> {
    let mut fresh = SecretBytes::new([0; 32]);
    getrandom::fill(&mut *fresh).map_err(|_| Error::Random)?;
    #[cfg(p521_ct)]
    ct_probe::secret(&mut *fresh);
    Ok(fresh)
}

impl<'a> Reservation<'a> {
    /// Draw fresh OS randomness for a single early reservation.
    pub fn new(signer: &'a SigningKey) -> Result<Self> {
        Self::early(signer, &*entropy()?)
    }

    fn early(signer: &'a SigningKey, fresh: &[u8; 32]) -> Result<Self> {
        Self::derive(
            signer,
            ["musig/early/nonce1", "musig/early/nonce2"],
            &[fresh, &*signer.to_bytes(), &signer.public_key().to_bytes()],
        )
    }

    fn derive(signer: &'a SigningKey, tags: [&str; 2], parts: &[&[u8]]) -> Result<Self> {
        let secret = tags.map(|tag| SecretBytes::new(draw(tag, parts).to_bytes()));
        let mut public = [0; 132];
        for (chunk, k) in public.as_chunks_mut::<66>().0.iter_mut().zip(secret.iter()) {
            chunk.copy_from_slice(&PublicKey(super::generator_mul(k)?).to_bytes());
        }
        Ok(Self {
            signer,
            secret,
            public,
        })
    }

    /// The public pair may be shared before the roster is available.
    pub fn public_nonce(&self) -> [u8; 132] {
        self.public
    }

    /// Consume the reservation even if the signer is absent from the roster.
    pub fn claim(self, roster: &'a Roster) -> Result<Pending<'a>> {
        let index = roster.index(self.signer.public_key())?;
        Ok(Pending {
            roster,
            index,
            pair: self,
        })
    }
}

impl<'a> Pending<'a> {
    /// Send this pair to peers before the message is available.
    pub fn public_nonce(&self) -> [u8; 132] {
        self.pair.public_nonce()
    }

    /// Fix the message without recomputing the announced pair.
    pub fn bind(self, msg: [u8; 32]) -> Session<'a> {
        Session { pending: self, msg }
    }
}

impl Roster {
    /// Aggregate two or more distinct keys in the supplied order.
    pub fn new(keys: &[PublicKey]) -> Result<Self> {
        if keys.len() < 2 {
            return Err(Error::Session);
        }
        let mut seen = std::collections::HashSet::new();
        let mut encoded = Vec::new();
        for key in keys {
            let bytes = key.to_bytes();
            if !seen.insert(bytes) {
                return Err(Error::Session);
            }
            encoded.extend_from_slice(&bytes);
        }
        let list = expand("musig/list", &[&encoded]);
        let mut members = Vec::with_capacity(keys.len());
        let mut sum = None;
        for (i, &key) in keys.iter().enumerate() {
            // The second weight is always one. Its position is public.
            if i == 1 {
                sum = backend::add(sum, key.point())?;
                members.push((key, Scalar::ONE));
                continue;
            }
            let a = draw("musig/weight", &[&list, &key.to_bytes()]);
            if a == Scalar::ZERO {
                return Err(Error::Scalar);
            }
            sum = backend::linear(sum, key.point(), a)?;
            members.push((key, a));
        }
        Ok(Self {
            members,
            list,
            verifier: Verifier::new(PublicKey::finite(sum)?),
            tweak: Scalar::ZERO,
        })
    }

    /// Aggregate in lexicographic packed-byte order. Nonces and shares
    /// must follow the resulting order returned by [Self::signing_keys].
    pub fn sorted(keys: &[PublicKey]) -> Result<Self> {
        let mut ordered = keys.to_vec();
        ordered.sort_by_cached_key(|key| key.to_bytes());
        Self::new(&ordered)
    }

    /// Individual signing keys in protocol order, unaffected by tweaks.
    pub fn signing_keys(&self) -> impl ExactSizeIterator<Item = PublicKey> + '_ {
        self.members.iter().map(|m| m.0)
    }

    /// Append canonical additive tweaks in order. Even an intermediate
    /// infinity is invalid. Authenticate the resulting key before signing.
    pub fn with_tweaks(mut self, tweaks: &[[u8; 66]]) -> Result<Self> {
        for bytes in tweaks {
            let t = scalar(bytes)?;
            self.verifier = Verifier::new(PublicKey(backend::tweak(self.public_key().point(), t)?));
            self.tweak += t;
        }
        Ok(self)
    }

    /// Verification key for the final signature.
    pub fn public_key(&self) -> PublicKey {
        self.verifier.key
    }

    /// Precompute the aggregate key's table for repeated final signature
    /// checks. Applying a tweak discards the previous table.
    pub fn prepare_verifier(&self) -> &Verifier {
        self.verifier.prepare()
    }

    /// Generate fresh nonces with OS randomness. Never restore a live
    /// session from a snapshot or duplicate it across a process fork.
    pub fn start<'a>(&'a self, signer: &'a SigningKey, msg: [u8; 32]) -> Result<Session<'a>> {
        Ok(self.prepare(signer, Some(&msg), &*entropy()?)?.bind(msg))
    }

    /// Reserve fresh nonces for this roster before the message is known.
    pub fn preprocess<'a>(&'a self, signer: &'a SigningKey) -> Result<Pending<'a>> {
        self.prepare(signer, None, &*entropy()?)
    }

    fn index(&self, key: PublicKey) -> Result<usize> {
        self.members
            .iter()
            .position(|m| m.0 == key)
            .ok_or(Error::Session)
    }

    fn prepare<'a>(
        &'a self,
        signer: &'a SigningKey,
        msg: Option<&[u8; 32]>,
        fresh: &[u8; 32],
    ) -> Result<Pending<'a>> {
        let p = signer.public_key();
        let index = self.index(p)?;
        let secret = signer.to_bytes();
        let pk = p.to_bytes();
        let q = self.public_key().to_bytes();
        let pair = match msg {
            Some(m) => Reservation::derive(
                signer,
                ["musig/nonce1", "musig/nonce2"],
                &[fresh, &*secret, &pk, &self.list, &q, m],
            )?,
            None => Reservation::derive(
                signer,
                ["musig/pre/nonce1", "musig/pre/nonce2"],
                &[fresh, &*secret, &pk, &self.list, &q],
            )?,
        };
        Ok(Pending {
            roster: self,
            index,
            pair,
        })
    }

    /// Verify one share against the complete nonce list, using its
    /// zero-based roster index. Combination always rechecks all shares.
    pub fn verify_share(
        &self,
        msg: &[u8; 32],
        pairs: &[[u8; 132]],
        index: usize,
        share: &[u8; 66],
    ) -> Result<()> {
        if index >= self.members.len() {
            return Err(Error::Session);
        }
        Round::new(self, msg, pairs)?.verify(self, index, scalar(share)?)
    }

    /// Check every share in roster order and verify the resulting signature.
    pub fn combine(
        &self,
        msg: &[u8; 32],
        pairs: &[[u8; 132]],
        shares: &[[u8; 66]],
    ) -> Result<super::Signature> {
        if shares.len() != self.members.len() {
            return Err(Error::Session);
        }
        let round = Round::new(self, msg, pairs)?;
        let mut sum = Scalar::ZERO;
        for (i, share) in shares.iter().enumerate() {
            let s = scalar(share)?;
            round.verify(self, i, s)?;
            sum += s;
        }
        // Individual shares cover the original roster. Correct the sum once.
        checked(&self.verifier, msg, round.r, sum + round.e * self.tweak)
    }
}

struct Round {
    pairs: Vec<(Point, Point)>,
    b: Scalar,
    r: PublicKey,
    e: Scalar,
}
impl Round {
    fn new(roster: &Roster, msg: &[u8; 32], encoded: &[[u8; 132]]) -> Result<Self> {
        if encoded.len() != roster.members.len() {
            return Err(Error::Session);
        }
        let mut seen = std::collections::HashSet::new();
        let mut pairs = Vec::with_capacity(encoded.len());
        let (mut u, mut v) = (None, None);
        for pair in encoded {
            if !seen.insert(pair) {
                return Err(Error::Session);
            }
            let x = PublicKey::from_bytes(pair[..66].try_into().unwrap())?.point();
            let y = PublicKey::from_bytes(pair[66..].try_into().unwrap())?.point();
            u = backend::add(u, x)?;
            v = backend::add(v, y)?;
            pairs.push((x, y));
        }
        let b = draw(
            "musig/binding",
            &[
                &PublicKey::finite(u)?.to_bytes(),
                &PublicKey::finite(v)?.to_bytes(),
                &roster.public_key().to_bytes(),
                msg,
            ],
        );
        let r = PublicKey::finite(backend::linear(u, v.ok_or(Error::Point)?, b)?)?;
        Ok(Self {
            pairs,
            b,
            r,
            e: challenge(r, roster.public_key(), msg),
        })
    }
    fn verify(&self, roster: &Roster, i: usize, s: Scalar) -> Result<()> {
        let (u, v) = self.pairs[i];
        let (p, a) = roster.members[i];
        // An individual bound nonce may be infinity. Keep that identity
        // separate from a malformed input or a failed operation.
        let nonce = backend::linear(Some(u), v, self.b)?;
        let rhs = backend::linear(nonce, p.point(), self.e * a)?;
        super::equation(s, rhs)
    }
}
impl Session<'_> {
    /// Send this nonce pair to the other signers.
    pub fn public_nonce(&self) -> [u8; 132] {
        self.pending.public_nonce()
    }

    /// Supply all nonce pairs in roster order, including our own.
    /// Consumes the session even on failure.
    ///
    /// ```compile_fail,E0382
    /// use p521_bitcoin::musig2::Session;
    /// fn reuse(s: Session<'_>) {
    ///     let _ = s.sign(&[]);
    ///     let _ = s.sign(&[]);
    /// }
    /// ```
    pub fn sign(self, pairs: &[[u8; 132]]) -> Result<[u8; 66]> {
        let Pending {
            roster,
            index,
            pair,
        } = self.pending;
        if pairs.get(index) != Some(&pair.public) {
            return Err(Error::Session);
        }
        let round = Round::new(roster, &self.msg, pairs)?;
        let s = Scalar::from_secret(&pair.secret[0])
            + round.b * Scalar::from_secret(&pair.secret[1])
            + round.e * roster.members[index].1 * pair.signer.secret();
        round.verify(roster, index, s)?;
        Ok(s.to_bytes())
    }
}

#[test]
fn session_vectors() {
    macro_rules! vectors {
        ($dir:literal) => {
            [
                include_str!(concat!("../tests/vectors/", $dir, "session.txt")),
                include_str!(concat!("../tests/vectors/", $dir, "preprocess.txt")),
                include_str!(concat!("../tests/vectors/", $dir, "tweaked.txt")),
            ]
        };
    }
    let cases = match super::VERSION {
        4 => vectors!(""),
        5 => vectors!("v5/"),
        6 => vectors!("v6/"),
        _ => unreachable!(),
    };
    for (first, expected) in [8, 10, 12].into_iter().zip(cases) {
        check_session(first, expected);
    }
}

#[cfg(test)]
fn check_session(first: u8, expected: &str) {
    let number = |n| {
        let mut b = [0; 32];
        b[31] = n;
        b
    };
    let keys = [3, 5].map(|n| {
        let mut b = [0; 66];
        b[65] = n;
        SigningKey::from_bytes(&b).unwrap()
    });
    let roster = Roster::new(&keys.each_ref().map(SigningKey::public_key)).unwrap();
    let roster = if first == 12 {
        // A prepared aggregate must never survive a change of key.
        roster.prepare_verifier();
        roster
            .with_tweaks(&[7, 11].map(|n| Scalar::from(n as u64).to_bytes()))
            .unwrap()
    } else {
        roster
    };
    if first == 10 {
        roster.prepare_verifier();
    }
    let msg = number(1);
    let sessions = [0, 1].map(|i| {
        let seed = number(first + i as u8);
        let pending = match (first, i) {
            (12, 0) => Reservation::early(&keys[i], &seed).unwrap().claim(&roster),
            (10, _) => roster.prepare(&keys[i], None, &seed),
            _ => roster.prepare(&keys[i], Some(&msg), &seed),
        };
        pending.unwrap().bind(msg)
    });
    let pairs = sessions.each_ref().map(Session::public_nonce);
    let shares = sessions.map(|s| s.sign(&pairs).unwrap());
    let sig = roster.combine(&msg, &pairs, &shares).unwrap();
    let mut actual = String::new();
    for (name, data) in [
        ("aggregate", &roster.public_key().to_bytes()[..]),
        ("nonceA", &pairs[0]),
        ("nonceB", &pairs[1]),
        ("shareA", &shares[0]),
        ("shareB", &shares[1]),
        ("combined", &sig),
    ] {
        actual.push_str(&format!("{name} {}\n", hex::encode(data)));
    }
    assert_eq!(actual, expected);
}

#[test]
fn reject_intermediate_infinity() {
    let keys = [3, 5].map(|n| {
        SigningKey::from_scalar(Scalar::from(n as u64))
            .unwrap()
            .public_key()
    });
    let roster = Roster::new(&keys).unwrap();
    let offset = -(roster.members[0].1 * Scalar::from(3u64) + Scalar::from(5u64));
    let tweaks = [offset.to_bytes(), Scalar::ONE.to_bytes()];
    assert!(matches!(roster.with_tweaks(&tweaks), Err(Error::Point)));
}
