//! Draft 4 MuSig2. Authenticate the roster, aggregate key and message
//! independently. Never fork, snapshot, serialize or restore a live nonce.
//! Each reservation consumes 32 fresh bytes from the caller's CSPRNG.
use super::{EMPTY, Extra, PublicKey, Secret, SigningKey, Work, signing, transcript, verify};
use fastp::Point;
use rand_core::TryCryptoRng;

type Scalar = [u8; 66];
type Pair = [u8; 132];
type Curve<'a> = Extra<'a, 66>;

const ONE: Scalar = {
    let mut one = [0; 66];
    one[65] = 1;
    one
};

fn draw(tag: &[u8], fields: &[&[u8]]) -> Scalar {
    transcript::reduce(transcript::expand(tag, fields))
}

// All scalar inputs and results in this helper are public.
fn sum(c: &Curve<'_>, x: Scalar, y: Scalar, factor: Option<&Scalar>) -> Scalar {
    let mut out = Secret::zero();
    c.scalar_sum(&mut out, &Secret(x), &Secret(y), factor);
    out.0
}

// In a partial sum, infinity is the identity. Reject it at each boundary
// where the draft requires an encoded point.
fn add(
    c: &Curve<'_>,
    w: &mut Work,
    acc: Option<Point<66>>,
    p: Point<66>,
) -> Result<Option<Point<66>>, fastp::Error> {
    match acc {
        None => Ok(Some(p)),
        Some(a) => c.public_add(w, &a, &p),
    }
}

pub(super) fn distinct<const L: usize>(items: &[[u8; L]]) -> bool {
    items
        .iter()
        .enumerate()
        .all(|(i, item)| !items[..i].contains(item))
}

pub(super) fn local_pair(pairs: &[Pair], index: usize, own: &Pair) -> bool {
    pairs.get(index) == Some(own)
}

/// Fixed-capacity roster of exactly N distinct packed public keys.
/// Storage scales with N. Only use sizes that fit the target stack.
pub struct Roster<const N: usize> {
    keys: [Scalar; N],
    points: [Point<66>; N],
    weights: [Scalar; N],
    list: [u8; 64],
    pk: Scalar,
    tweak: Scalar,
}

impl<const N: usize> Roster<N> {
    /// Aggregate in the supplied order. The second member has weight one.
    pub fn new(c: &Curve<'_>, w: &mut Work, keys: [[u8; 66]; N]) -> Option<Self> {
        if N < 2 || !distinct(&keys) {
            return None;
        }
        let list = transcript::expand::<64>(b"musig/list", &[keys.as_flattened()]);
        let mut points = [EMPTY; N];
        let mut weights = [ONE; N];
        let mut acc = None;
        for (i, key) in keys.iter().enumerate() {
            let p = PublicKey::parse(c, w, key)?.point;
            points[i] = p;
            let weighted = if i == 1 {
                p
            } else {
                weights[i] = draw(b"musig/weight", &[&list, key]);
                c.public_multiple(w, &p, &weights[i]).ok()??
            };
            acc = add(c, w, acc, weighted).ok()?;
        }
        Some(Self {
            keys,
            points,
            weights,
            list,
            pk: signing::packed(acc?),
            tweak: [0; 66],
        })
    }

    /// Aggregate in lexicographic packed-byte order.
    pub fn sorted(c: &Curve<'_>, w: &mut Work, mut keys: [[u8; 66]; N]) -> Option<Self> {
        keys.sort_unstable();
        Self::new(c, w, keys)
    }

    /// Nonce pairs and shares must follow this order, including after tweaks.
    pub fn signing_keys(&self) -> &[[u8; 66]; N] {
        &self.keys
    }

    /// The final packed aggregate key.
    pub fn public_key(&self) -> &[u8; 66] {
        &self.pk
    }

    /// Apply exact canonical offsets, rejecting infinity at any step.
    pub fn with_tweaks(mut self, c: &Curve<'_>, w: &mut Work, tweaks: &[[u8; 66]]) -> Option<Self> {
        let mut point = PublicKey::parse(c, w, &self.pk)?.point;
        for t in tweaks {
            if t >= &transcript::ORDER {
                return None;
            }
            point = c.add_public_tweak(w, &point, t).ok()?;
            self.tweak = sum(c, self.tweak, *t, None);
        }
        self.pk = signing::packed(point);
        Some(self)
    }

    fn position(&self, pk: &Scalar) -> Option<usize> {
        self.keys.iter().position(|key| key == pk)
    }

    fn prepare<'a>(
        &'a self,
        c: &Curve<'_>,
        w: &mut Work,
        signer: &'a SigningKey,
        msg: Option<&[u8; 32]>,
        rng: &mut impl TryCryptoRng,
    ) -> Option<Pending<'a, N>> {
        let pk = signer.public_key(c, w)?;
        let index = self.position(&pk)?;
        let fresh = entropy(rng)?;
        let pair = match msg {
            Some(m) => Reservation::derive(
                c,
                w,
                signer,
                pk,
                [b"musig/nonce1", b"musig/nonce2"],
                &[&fresh.0, &signer.scalar.0, &pk, &self.list, &self.pk, m],
            )?,
            None => Reservation::derive(
                c,
                w,
                signer,
                pk,
                [b"musig/pre/nonce1", b"musig/pre/nonce2"],
                &[&fresh.0, &signer.scalar.0, &pk, &self.list, &self.pk],
            )?,
        };
        Some(Pending {
            roster: self,
            index,
            pair,
        })
    }

    /// Generate a fresh message-bound pair. Prefer this when the message is known.
    pub fn start<'a>(
        &'a self,
        c: &Curve<'_>,
        w: &mut Work,
        signer: &'a SigningKey,
        msg: [u8; 32],
        rng: &mut impl TryCryptoRng,
    ) -> Option<Session<'a, N>> {
        Some(self.prepare(c, w, signer, Some(&msg), rng)?.bind(msg))
    }

    /// Reserve for this roster, then bind one message before signing.
    pub fn preprocess<'a>(
        &'a self,
        c: &Curve<'_>,
        w: &mut Work,
        signer: &'a SigningKey,
        rng: &mut impl TryCryptoRng,
    ) -> Option<Pending<'a, N>> {
        self.prepare(c, w, signer, None, rng)
    }

    /// Verify one canonical share against the complete ordered nonce list.
    pub fn verify_share(
        &self,
        c: &Curve<'_>,
        w: &mut Work,
        msg: &[u8; 32],
        pairs: &[[u8; 132]],
        index: usize,
        share: &[u8; 66],
    ) -> bool {
        index < N
            && share < &transcript::ORDER
            && Round::new(c, w, self, msg, pairs)
                .is_some_and(|r| r.check(c, w, self, index, &Secret(*share)))
    }

    /// Verify every share, apply the aggregate tweak once, then verify the signature.
    pub fn combine(
        &self,
        c: &Curve<'_>,
        w: &mut Work,
        msg: &[u8; 32],
        pairs: &[[u8; 132]],
        shares: &[[u8; 66]],
    ) -> Option<[u8; 132]> {
        if shares.len() != N {
            return None;
        }
        let round = Round::new(c, w, self, msg, pairs)?;
        let mut total = [0; 66];
        for (i, share) in shares.iter().enumerate() {
            if share >= &transcript::ORDER || !round.check(c, w, self, i, &Secret(*share)) {
                return None;
            }
            total = sum(c, total, *share, None);
        }
        let mut sig = [0; 132];
        sig[..66].copy_from_slice(&round.r);
        sig[66..].copy_from_slice(&sum(c, total, self.tweak, Some(&round.e)));
        verify(c, w, &self.pk, msg, &sig).then_some(sig)
    }
}

fn entropy(rng: &mut impl TryCryptoRng) -> Option<Secret<32>> {
    let mut fresh = Secret::zero();
    rng.try_fill_bytes(&mut fresh.0).ok()?;
    Some(fresh)
}

/// An early nonce pair tied to one signer. This handle is consumed on claim.
///
/// ```compile_fail,E0382
/// use hashstone_fastp::musig2::{Reservation,Roster};
/// fn twice<'a>(pair: Reservation<'a>, roster: &'a Roster<2>) {
///     let _ = pair.claim(roster);
///     let _ = pair.claim(roster);
/// }
/// ```
pub struct Reservation<'a> {
    signer: &'a SigningKey,
    pk: Scalar,
    first: Secret<66>,
    second: Secret<66>,
    public: Pair,
}

impl<'a> Reservation<'a> {
    /// Generate two nonces before the roster is known.
    pub fn new(
        c: &Curve<'_>,
        w: &mut Work,
        signer: &'a SigningKey,
        rng: &mut impl TryCryptoRng,
    ) -> Option<Self> {
        let pk = signer.public_key(c, w)?;
        let fresh = entropy(rng)?;
        Self::derive(
            c,
            w,
            signer,
            pk,
            [b"musig/early/nonce1", b"musig/early/nonce2"],
            &[&fresh.0, &signer.scalar.0, &pk],
        )
    }

    fn derive(
        c: &Curve<'_>,
        w: &mut Work,
        signer: &'a SigningKey,
        pk: Scalar,
        tags: [&[u8]; 2],
        fields: &[&[u8]],
    ) -> Option<Self> {
        let [first, second] = tags.map(|tag| transcript::secret_draw(tag, fields));
        let mut public = [0; 132];
        for (bytes, k) in public
            .as_chunks_mut::<66>()
            .0
            .iter_mut()
            .zip([&first, &second])
        {
            bytes.copy_from_slice(&signing::packed(c.secret_point(w, k).ok()?));
        }
        Some(Self {
            signer,
            pk,
            first,
            second,
            public,
        })
    }

    /// Public commitment pair. No nonce scalars leave this handle.
    pub fn public_nonce(&self) -> [u8; 132] {
        self.public
    }

    /// Consume this reservation even when its signer is absent.
    pub fn claim<const N: usize>(self, roster: &'a Roster<N>) -> Option<Pending<'a, N>> {
        let index = roster.position(&self.pk)?;
        Some(Pending {
            roster,
            index,
            pair: self,
        })
    }
}

/// A roster-bound pair waiting for a single message.
pub struct Pending<'a, const N: usize> {
    roster: &'a Roster<N>,
    index: usize,
    pair: Reservation<'a>,
}

impl<'a, const N: usize> Pending<'a, N> {
    /// The same public pair as the underlying reservation.
    pub fn public_nonce(&self) -> [u8; 132] {
        self.pair.public
    }

    /// Fix the message without changing the announced pair.
    pub fn bind(self, msg: [u8; 32]) -> Session<'a, N> {
        Session { pending: self, msg }
    }
}

/// Single-use signing attempt. Failure consumes the session too.
///
/// ```compile_fail,E0382
/// use hashstone_fastp::{Extra, Work, musig2::Session};
/// fn twice(s: Session<'_,2>, c: &Extra<'_,66>, w: &mut Work) {
///     let _ = s.sign(c,w,&[]);
///     let _ = s.sign(c,w,&[]);
/// }
/// ```
pub struct Session<'a, const N: usize> {
    pending: Pending<'a, N>,
    msg: [u8; 32],
}

impl<const N: usize> Session<'_, N> {
    /// Send this pair to the other members.
    pub fn public_nonce(&self) -> [u8; 132] {
        self.pending.public_nonce()
    }

    /// Check the complete nonce list and the local share before releasing it.
    pub fn sign(self, c: &Curve<'_>, w: &mut Work, pairs: &[[u8; 132]]) -> Option<[u8; 66]> {
        let Pending {
            roster,
            index,
            pair,
        } = self.pending;
        if !local_pair(pairs, index, &pair.public) {
            return None;
        }
        let round = Round::new(c, w, roster, &self.msg, pairs)?;
        let mut k = Secret::zero();
        c.scalar_sum(&mut k, &pair.first, &pair.second, Some(&round.b));
        let ea = round.coefficient(c, roster, index);
        let mut response = Secret::zero();
        c.scalar_sum(&mut response, &k, &pair.signer.scalar, Some(&ea));
        if !round.check(c, w, roster, index, &response) {
            return None;
        }
        Some(response.0)
    }
}

struct Round<const N: usize> {
    pairs: [[Point<66>; 2]; N],
    b: Scalar,
    r: Scalar,
    e: Scalar,
}

impl<const N: usize> Round<N> {
    fn new(
        c: &Curve<'_>,
        w: &mut Work,
        roster: &Roster<N>,
        msg: &[u8; 32],
        raw: &[Pair],
    ) -> Option<Self> {
        if raw.len() != N || !distinct(raw) {
            return None;
        }
        let mut pairs = [[EMPTY; 2]; N];
        let mut sums = [None; 2];
        for (pair, encoded) in pairs.iter_mut().zip(raw) {
            for (j, bytes) in encoded.as_chunks::<66>().0.iter().enumerate() {
                pair[j] = PublicKey::parse(c, w, bytes)?.point;
                sums[j] = add(c, w, sums[j], pair[j]).ok()?;
            }
        }
        let [u, v] = [sums[0]?, sums[1]?];
        let b = draw(
            b"musig/binding",
            &[&signing::packed(u), &signing::packed(v), &roster.pk, msg],
        );
        let r = signing::packed(c.public_rhs(w, &v, &u, &b).ok()??);
        let e = transcript::challenge(&r, &roster.pk, msg);
        Some(Self { pairs, b, r, e })
    }

    fn coefficient(&self, c: &Curve<'_>, roster: &Roster<N>, index: usize) -> Scalar {
        sum(c, [0; 66], roster.weights[index], Some(&self.e))
    }

    fn check(
        &self,
        c: &Curve<'_>,
        w: &mut Work,
        roster: &Roster<N>,
        index: usize,
        s: &Secret<66>,
    ) -> bool {
        let [u, v] = self.pairs[index];
        let ea = self.coefficient(c, roster, index);
        let key = &roster.points[index];
        let rhs = c
            .public_rhs(w, &v, &u, &self.b)
            .and_then(|bound| match bound {
                Some(nonce) => c.public_rhs(w, key, &nonce, &ea),
                None => c.public_multiple(w, key, &ea),
            });
        rhs.is_ok_and(|point| signing::response_matches(c, w, point, s))
    }
}

#[test]
fn public_sum_and_tweak_boundaries() {
    extern crate std;
    use super::{CURVE_WORDS, Cpu, EXTRA_WORDS, P521, adaptor::PreSignature};
    let mut w = Work::new();
    let mut a = std::vec![0;CURVE_WORDS];
    let mut b = std::vec![0;EXTRA_WORDS];
    let base = P521::new(&mut a, &mut w, Cpu::detect()).unwrap();
    let c = base.extend(&mut b, &mut w).unwrap();
    let mut two = ONE;
    two[65] = 2;
    let g = c.secret_point(&mut w, &Secret(ONE)).unwrap();
    let h = c.secret_point(&mut w, &Secret(two)).unwrap();
    let mut minus = transcript::ORDER;
    minus[65] -= 1;
    let neg = c.secret_point(&mut w, &Secret(minus)).unwrap();
    let double = c.public_add(&mut w, &g, &g).unwrap().unwrap();
    assert_eq!(double.0, h.0);
    assert!(c.public_add(&mut w, &g, &neg).unwrap().is_none());
    assert!(c.public_multiple(&mut w, &g, &[0; 66]).unwrap().is_none());
    assert!(c.public_multiple(&mut w, &g, &transcript::ORDER).is_err());

    let keys = [g, h].map(signing::packed);
    let roster = Roster::new(&c, &mut w, keys).unwrap();
    let mut cancel = [0; 132];
    cancel[..66].copy_from_slice(&keys[0]);
    cancel[66..].copy_from_slice(&keys[1]);
    let mut opposite = cancel;
    opposite[0] ^= 128;
    assert!(Round::new(&c, &mut w, &roster, &[0; 32], &[cancel, opposite]).is_none());
    opposite = cancel;
    opposite[66] ^= 128;
    assert!(Round::new(&c, &mut w, &roster, &[0; 32], &[cancel, opposite]).is_none());
    // Individual U_i + bV_i can be infinity even with a finite aggregate.
    let round = Round {
        pairs: [[g, h], [neg, g]],
        b: ONE,
        r: keys[0],
        e: ONE,
    };
    assert!(round.check(&c, &mut w, &roster, 1, &Secret(two)));
    let offset = sum(
        &c,
        [0; 66],
        sum(&c, roster.weights[0], two, None),
        Some(&minus),
    );
    assert!(roster.with_tweaks(&c, &mut w, &[offset, ONE]).is_none());

    // R=T must fail even if the response satisfies zG=eP.
    let mut bytes = [0; 132];
    bytes[..66].copy_from_slice(&keys[1]);
    bytes[66..].copy_from_slice(&transcript::challenge(&keys[1], &keys[0], b""));
    let pre = PreSignature::parse(&c, &mut w, &bytes).unwrap();
    let p = PublicKey::parse(&c, &mut w, &keys[0]).unwrap();
    let t = PublicKey::parse(&c, &mut w, &keys[1]).unwrap();
    assert!(!pre.verify(&c, &mut w, &p, b"", &t));
    bytes[66..].copy_from_slice(&transcript::ORDER);
    assert!(PreSignature::parse(&c, &mut w, &bytes).is_none());
}
