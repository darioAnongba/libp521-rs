//! Synthetic wallet experiments only. No implicit randomness or heap.
use super::{Extra, PublicKey, Secret, Work, transcript};
use fastp::Point;

pub(super) fn packed(p: Point<66>) -> [u8; 66] {
    let mut x = p.0[0];
    x[0] |= (p.0[1][65] & 1) << 7;
    x
}

/// A canonical, nonzero private scalar. The caller owns and must protect
/// the original input. No Debug, Clone or implicit serialization.
pub struct SigningKey {
    pub(super) scalar: Secret<66>,
}

impl SigningKey {
    /// Strict import. External keys are never reduced.
    pub fn from_bytes(raw: &[u8]) -> Option<Self> {
        let x = raw.try_into().ok()?;
        transcript::valid_secret(x).then(|| Self { scalar: Secret(*x) })
    }

    /// Compute the packed66 public key with the secret fixed-base comb.
    pub fn public_key(&self, curve: &Extra<'_, 66>, work: &mut Work) -> Option<[u8; 66]> {
        Some(packed(curve.secret_point(work, &self.scalar).ok()?))
    }

    pub(super) fn masked(&self, aux: &[u8; 32]) -> Secret<66> {
        let mut masked = Secret::zero();
        transcript::expand_into(b"schnorr/aux", &[aux], &mut masked.0);
        transcript::mask(&mut masked.0, &self.scalar.0);
        masked
    }

    /// Sign the original message, checking the equation before release.
    /// Supply fresh auxiliary randomness for each signature.
    pub fn sign(
        &self,
        curve: &Extra<'_, 66>,
        work: &mut Work,
        message: &[u8],
        aux: &[u8; 32],
    ) -> Option<[u8; 132]> {
        let pk = self.public_key(curve, work)?;
        let masked = self.masked(aux);
        let nonce = transcript::secret_draw(b"schnorr/nonce", &[&masked.0, &pk, message]);
        // The fixed-base routine rejects zero without retrying.
        let r = packed(curve.secret_point(work, &nonce).ok()?);
        let e = transcript::challenge(&r, &pk, message);
        let mut s = Secret::zero();
        curve.scalar_sum(&mut s, &nonce, &self.scalar, Some(&e));
        checked(curve, work, &pk, message, &r, &s)
    }
}

// Keep the unreleased response away from variable-time check_claim.
// Re-read the actual public encodings and recompute the challenge.
pub(super) fn checked(
    curve: &Extra<'_, 66>,
    work: &mut Work,
    pk: &[u8; 66],
    message: &[u8],
    r: &[u8; 66],
    s: &Secret<66>,
) -> Option<[u8; 132]> {
    let key = PublicKey::parse(curve, work, pk)?;
    let commitment = PublicKey::parse(curve, work, r)?;
    let e = transcript::challenge(r, pk, message);
    let rhs = curve
        .public_rhs(work, &key.point, &commitment.point, &e)
        .ok()?;
    if !response_matches(curve, work, rhs, s) {
        return None;
    }
    let mut sig = [0; 132];
    sig[..66].copy_from_slice(r);
    sig[66..].copy_from_slice(&s.0);
    Some(sig)
}

pub(super) fn response_matches(
    curve: &Extra<'_, 66>,
    work: &mut Work,
    rhs: Option<Point<66>>,
    s: &Secret<66>,
) -> bool {
    // Infinity is determined by the public RHS. Only then is s = 0 valid.
    match rhs {
        None => s.0.iter().fold(0, |acc, byte| acc | byte) == 0,
        Some(expected) => {
            let Ok(actual) = curve.secret_point(work, s) else {
                return false;
            };
            actual
                .0
                .as_flattened()
                .iter()
                .zip(expected.0.as_flattened())
                .fold(0, |acc, (x, y)| acc | (x ^ y))
                == 0
        }
    }
}

const PRIVATE: &[u8; 7] = b"P521\x04\x01\x00";

pub(super) fn header(raw: &[u8; 146]) -> bool {
    &raw[..7] == PRIVATE && (raw[7] != 0 || raw[8..16] == [0; 8])
}

fn split(tag: &[u8], parts: &[&[u8]]) -> (Secret<66>, Secret<64>) {
    let mut block = Secret::<130>::zero();
    transcript::expand_into(tag, parts, &mut block.0);
    let mut scalar = Secret::zero();
    scalar.0.copy_from_slice(&block.0[..66]);
    transcript::reduce_secret(&mut scalar.0);
    let mut chain = Secret::zero();
    chain.0.copy_from_slice(&block.0[66..]);
    (scalar, chain)
}

/// Private v4 HD node with a 64-byte chain code and exact origin.
pub struct PrivateNode {
    key: SigningKey,
    chain: Secret<64>,
    origin: [u8; 9],
}

impl PrivateNode {
    fn new(d: Secret<66>, chain: Secret<64>, origin: [u8; 9]) -> Option<Self> {
        transcript::valid_secret(&d.0).then_some(Self {
            key: SigningKey { scalar: d },
            chain,
            origin,
        })
    }

    /// Derive a master node from 32 through 64 seed bytes.
    pub fn master(seed: &[u8]) -> Option<Self> {
        if !(32..=64).contains(&seed.len()) {
            return None;
        }
        let (d, chain) = split(b"hd/master", &[seed]);
        Self::new(d, chain, [0; 9])
    }

    /// Import a plaintext private node. This does not authenticate its origin.
    pub fn from_private(raw: &[u8]) -> Option<Self> {
        let raw = raw.try_into().ok()?;
        if !header(raw) {
            return None;
        }
        Some(Self {
            key: SigningKey::from_bytes(&raw[80..])?,
            chain: Secret(raw[16..80].try_into().unwrap()),
            origin: raw[7..16].try_into().unwrap(),
        })
    }

    /// Borrow this node's signer.
    pub fn key(&self) -> &SigningKey {
        &self.key
    }

    /// Derive exactly one child. High bit set selects hardened derivation.
    /// Reject depth overflow and zero child keys without skipping an index.
    pub fn child(&self, curve: &Extra<'_, 66>, work: &mut Work, index: u32) -> Option<Self> {
        let mut origin = [0; 9];
        origin[0] = self.origin[0].checked_add(1)?;
        let pk = self.key.public_key(curve, work)?;
        origin[1..5].copy_from_slice(&transcript::identifier(&pk)[..4]);
        let i = index.to_be_bytes();
        origin[5..].copy_from_slice(&i);
        let (t, chain) = if index >= 1 << 31 {
            split(b"hd/hardened", &[&self.chain.0, &self.key.scalar.0, &i])
        } else {
            split(b"hd/normal", &[&self.chain.0, &pk, &i])
        };
        let mut d = Secret::zero();
        curve.scalar_sum(&mut d, &self.key.scalar, &t, None);
        Self::new(d, chain, origin)
    }

    fn prefix(&self, out: &mut [u8; 146]) {
        out[..7].copy_from_slice(PRIVATE);
        out[7..16].copy_from_slice(&self.origin);
        out[16..80].copy_from_slice(&self.chain.0);
    }

    /// Export a plaintext private envelope. Protect this like a seed.
    pub fn to_private(&self) -> Secret<146> {
        let mut out = Secret::zero();
        self.prefix(&mut out.0);
        out.0[80..].copy_from_slice(&self.key.scalar.0);
        out
    }

    /// Export the corresponding public envelope, preserving its full origin.
    pub fn to_public(&self, curve: &Extra<'_, 66>, work: &mut Work) -> Option<[u8; 146]> {
        let mut out = [0; 146];
        self.prefix(&mut out);
        out[6] = 1;
        out[80..].copy_from_slice(&self.key.public_key(curve, work)?);
        Some(out)
    }
}

#[test]
fn response_and_child_boundaries() {
    extern crate std;
    use super::{CURVE_WORDS, Cpu, EXTRA_WORDS, P521};
    let mut work = Work::new();
    let mut storage = std::vec![0; CURVE_WORDS];
    let mut extra = std::vec![0; EXTRA_WORDS];
    let curve = P521::new(&mut storage, &mut work, Cpu::detect()).unwrap();
    let curve = curve.extend(&mut extra, &mut work).unwrap();
    let mut one = Secret::zero();
    one.0[65] = 1;
    let mut two = Secret::zero();
    two.0[65] = 2;
    let zero = Secret::zero();
    let mut minus = Secret(transcript::ORDER);
    minus.0[65] -= 1;
    let g = curve.secret_point(&mut work, &one).unwrap();
    assert!(curve.secret_point(&mut work, &zero).is_err());
    assert!(SigningKey::from_bytes(&transcript::ORDER).is_none());
    assert!(SigningKey::from_bytes(&minus.0).is_some());
    // e=0, R=eP and R=-eP exercise every exceptional public sum.
    for (e, good, bad) in [
        (&zero, &one, &two),
        (&one, &two, &zero),
        (&minus, &zero, &one),
    ] {
        let rhs = curve.public_rhs(&mut work, &g, &g, &e.0).unwrap();
        assert!(response_matches(&curve, &mut work, rhs, good));
        assert!(!response_matches(&curve, &mut work, rhs, bad));
        assert!(!response_matches(
            &curve,
            &mut work,
            rhs,
            &Secret(transcript::ORDER)
        ));
    }
    let mut result = Secret::zero();
    curve.scalar_sum(&mut result, &one, &zero, None);
    assert_eq!(result.0, one.0);
    curve.scalar_sum(&mut result, &minus, &one, None);
    assert!(PrivateNode::new(result, Secret::zero(), [0; 9]).is_none());
    let signer = SigningKey::from_bytes(&minus.0).unwrap();
    let pk = signer.public_key(&curve, &mut work).unwrap();
    let sig = signer
        .sign(&curve, &mut work, b"message", &[7; 32])
        .unwrap();
    let r = sig[..66].try_into().unwrap();
    let mut s = Secret(sig[66..].try_into().unwrap());
    assert!(checked(&curve, &mut work, &pk, b"changed", r, &s).is_none());
    s.0[65] ^= 1;
    assert!(checked(&curve, &mut work, &pk, b"message", r, &s).is_none());
}
