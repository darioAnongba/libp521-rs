//! Ordered MuSig2 with a known message. Authenticate the
//! entire roster and check the aggregate key before starting a session.
use super::{
    Error, Point, PublicKey, Result, Scalar, SigningKey, challenge, checked,
    transcript::{draw, expand, scalar},
};
use zeroize::Zeroizing;

/// Ordered signer list with fixed weights.
pub struct Roster {
    members: Vec<(PublicKey, Scalar)>,
    list: [u8; 64],
    key: PublicKey,
    tweak: Scalar,
}

/// One signing attempt. Neither cloneable nor serializable.
pub struct Session<'a> {
    roster: &'a Roster,
    signer: &'a SigningKey,
    index: usize,
    msg: [u8; 32],
    secret: Zeroizing<[Scalar; 2]>,
    public: [u8; 132],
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
        let mut members = Vec::new();
        let mut sum = Point::IDENTITY;
        for (i, &key) in keys.iter().enumerate() {
            let a = if i == 1 {
                Scalar::ONE
            } else {
                draw("musig/weight", &[&list, &key.to_bytes()])
            };
            if a == Scalar::ZERO {
                return Err(Error::Scalar);
            }
            sum += key.point() * a;
            members.push((key, a));
        }
        Ok(Self {
            members,
            list,
            key: PublicKey::finite(sum)?,
            tweak: Scalar::ZERO,
        })
    }

    /// Append canonical additive tweaks in order. Even an intermediate
    /// infinity is invalid. Authenticate the resulting key before signing.
    pub fn with_tweaks(mut self, tweaks: &[[u8; 66]]) -> Result<Self> {
        for bytes in tweaks {
            let t = scalar(bytes)?;
            self.key = PublicKey::finite(self.key.point() + Point::GENERATOR * t)?;
            self.tweak += t;
        }
        Ok(self)
    }

    /// Verification key for the final signature.
    pub fn public_key(&self) -> PublicKey {
        self.key
    }

    /// Generate fresh nonces with OS randomness. Never restore a live
    /// session from a snapshot or duplicate it across a process fork.
    pub fn start<'a>(&'a self, signer: &'a SigningKey, msg: [u8; 32]) -> Result<Session<'a>> {
        let mut fresh = Zeroizing::new([0; 32]);
        getrandom::fill(&mut *fresh).map_err(|_| Error::Random)?;
        self.start_with(signer, msg, &fresh)
    }

    fn start_with<'a>(
        &'a self,
        signer: &'a SigningKey,
        msg: [u8; 32],
        fresh: &[u8; 32],
    ) -> Result<Session<'a>> {
        let p = signer.public_key();
        let index = self
            .members
            .iter()
            .position(|m| m.0 == p)
            .ok_or(Error::Session)?;
        let nonce = |tag| {
            draw(
                tag,
                &[
                    fresh,
                    &*signer.to_bytes(),
                    &p.to_bytes(),
                    &self.list,
                    &self.key.to_bytes(),
                    &msg,
                ],
            )
        };
        let secret = Zeroizing::new([nonce("musig/nonce1"), nonce("musig/nonce2")]);
        let mut public = [0; 132];
        for (chunk, k) in public.as_chunks_mut::<66>().0.iter_mut().zip(secret.iter()) {
            chunk.copy_from_slice(&PublicKey::finite(Point::GENERATOR * *k)?.to_bytes());
        }
        Ok(Session {
            roster: self,
            signer,
            index,
            msg,
            secret,
            public,
        })
    }

    /// Check every share in roster order and verify the resulting signature.
    pub fn combine(
        &self,
        msg: &[u8; 32],
        pairs: &[[u8; 132]],
        shares: &[[u8; 66]],
    ) -> Result<[u8; 132]> {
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
        checked(self.key, msg, round.r, sum + round.e * self.tweak)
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
        let mut pairs = Vec::new();
        let (mut u, mut v) = (Point::IDENTITY, Point::IDENTITY);
        for pair in encoded {
            if !seen.insert(pair) {
                return Err(Error::Session);
            }
            let x = PublicKey::from_bytes(pair[..66].try_into().unwrap())?.point();
            let y = PublicKey::from_bytes(pair[66..].try_into().unwrap())?.point();
            u += x;
            v += y;
            pairs.push((x, y));
        }
        let b = draw(
            "musig/binding",
            &[
                &PublicKey::finite(u)?.to_bytes(),
                &PublicKey::finite(v)?.to_bytes(),
                &roster.key.to_bytes(),
                msg,
            ],
        );
        let r = PublicKey::finite(u + v * b)?;
        Ok(Self {
            pairs,
            b,
            r,
            e: challenge(r, roster.key, msg),
        })
    }
    fn verify(&self, roster: &Roster, i: usize, s: Scalar) -> Result<()> {
        let (u, v) = self.pairs[i];
        let (p, a) = roster.members[i];
        if Point::GENERATOR * s != u + v * self.b + p.point() * (self.e * a) {
            return Err(Error::Verification);
        }
        Ok(())
    }
}
impl Session<'_> {
    /// Send this nonce pair to the other signers.
    pub fn public_nonce(&self) -> [u8; 132] {
        self.public
    }
    /// Supply all nonce pairs in roster order, including our own.
    /// Consumes the session even on failure.
    pub fn sign(self, pairs: &[[u8; 132]]) -> Result<[u8; 66]> {
        if pairs.get(self.index) != Some(&self.public) {
            return Err(Error::Session);
        }
        let round = Round::new(self.roster, &self.msg, pairs)?;
        let s = self.secret[0]
            + round.b * self.secret[1]
            + round.e * self.roster.members[self.index].1 * self.signer.secret();
        round.verify(self.roster, self.index, s)?;
        Ok(s.to_bytes().into())
    }
}

#[test]
fn bound_session_vector() {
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
    let msg = number(1);
    let sessions = [0, 1].map(|i| {
        roster
            .start_with(&keys[i], msg, &number(8 + i as u8))
            .unwrap()
    });
    let pairs = sessions.each_ref().map(Session::public_nonce);
    let shares = sessions.map(|s| s.sign(&pairs).unwrap());
    let sig = roster.combine(&msg, &pairs, &shares).unwrap();
    let mut actual = String::new();
    for (name, data) in [
        ("aggregate", &roster.key.to_bytes()[..]),
        ("nonceA", &pairs[0]),
        ("nonceB", &pairs[1]),
        ("shareA", &shares[0]),
        ("shareB", &shares[1]),
        ("combined", &sig),
    ] {
        actual.push_str(&format!("{name} {}\n", hex::encode(data)));
    }
    assert_eq!(actual, include_str!("../tests/vectors/session.txt"));
}

#[test]
fn reject_intermediate_infinity() {
    let keys =
        [3, 5].map(|n| PublicKey::finite(Point::GENERATOR * Scalar::from(n as u64)).unwrap());
    let roster = Roster::new(&keys).unwrap();
    let offset = -(roster.members[0].1 * Scalar::from(3u64) + Scalar::from(5u64));
    let tweaks = [offset.to_bytes().into(), Scalar::ONE.to_bytes().into()];
    assert!(matches!(roster.with_tweaks(&tweaks), Err(Error::Point)));
}
