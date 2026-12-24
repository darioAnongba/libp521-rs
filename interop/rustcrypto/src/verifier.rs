//! Fixed-schedule multiplication by the Schnorr challenge.
use super::{
    Point, PublicKey, Result, Scalar, Signature, VERSION, challenge, equation, generator_mul,
    parse_signature,
};
use p521::{NistP521, elliptic_curve::Group};
use primeorder::{LookupTable, Radix16Decomposition, Radix16Digits};
use std::sync::OnceLock;

// One digit per nibble plus the final carry. The short drafts hash
// exactly 32 bytes for e. Responses, weights and binding factors are
// still full-width and must never use the short schedule.
const DIGITS: usize = if VERSION == 4 { 133 } else { 65 };
const WIDTH: usize = if VERSION == 4 { 7 } else { 5 };
const ROWS: usize = DIGITS / WIDTH;
const _: () = assert!(ROWS * WIDTH == DIGITS);

/// A reusable Schnorr verifier bound to one public key and draft.
/// Construct it with [PublicKey::prepare_verifier] or [super::SigningKey::prepare_verifier].
pub struct Verifier {
    pub(super) key: PublicKey,
    tables: OnceLock<Box<[LookupTable<Point>]>>,
}

impl Verifier {
    pub(super) fn new(key: PublicKey) -> Self {
        Self {
            key,
            tables: OnceLock::new(),
        }
    }

    pub(super) fn prepare(&self) -> &Self {
        self.tables.get_or_init(|| {
            let mut base = self.key.point();
            let mut tables = Vec::with_capacity(ROWS);
            tables.push(LookupTable::new(base));
            for _ in 1..ROWS {
                for _ in 0..4 * WIDTH {
                    base = base.double();
                }
                tables.push(LookupTable::new(base));
            }
            tables.into_boxed_slice()
        });
        self
    }

    /// Check the same packed signature and equation as [PublicKey::verify].
    pub fn verify(&self, msg: &[u8], signature: &Signature) -> Result<()> {
        let (r, s) = parse_signature(signature)?;
        equation(generator_mul(&s), r.point() + self.challenge_point(r, msg))
    }

    pub(super) fn challenge_point(&self, r: PublicKey, msg: &[u8]) -> Point {
        self.multiply(&challenge(r, self.key, msg))
    }

    // Only accepts scalars from this draft's challenge function.
    fn multiply(&self, e: &Scalar) -> Point {
        if let Some(tables) = self.tables.get() {
            evaluate::<WIDTH>(tables, e)
        } else if VERSION == 4 {
            self.key.point() * e
        } else {
            evaluate::<DIGITS>(&[LookupTable::new(self.key.point())], e)
        }
    }
}

// Row j holds the first eight multiples of 16^(j * W) P. Combine
// columns from high to low in radix 16. Only public loop counters
// index tables. RustCrypto's select scans all eight points, even for 0.
fn evaluate<const W: usize>(tables: &[LookupTable<Point>], e: &Scalar) -> Point {
    let digits = Radix16Decomposition::<Radix16Digits<NistP521>>::new(e);
    let mut acc = Point::IDENTITY;
    for column in (0..W).rev() {
        if column != W - 1 {
            for _ in 0..4 {
                acc = acc.double();
            }
        }
        for (row, table) in tables.iter().enumerate() {
            acc += table.select(digits[row * W + column]);
        }
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::super::{Error, SigningKey, adaptor::AdaptorSecret};
    use super::*;

    #[test]
    fn challenge_windows_match_variable_base() {
        let pk = SigningKey::from_bytes(&[1; 66]).unwrap().public_key();
        let direct = Verifier::new(pk);
        let prepared = pk.prepare_verifier();
        let check = |e: Scalar, want: Point| {
            assert_eq!(direct.multiply(&e), want);
            assert_eq!(prepared.multiply(&e), want);
        };
        check(Scalar::ZERO, Point::IDENTITY);
        let mut e = Scalar::ONE;
        let mut want = pk.point();
        for _ in 0..if VERSION == 4 { 521 } else { 256 } {
            check(e, want);
            e += e;
            want = want.double();
        }
        // Carries across every row, including digit 64 in the short drafts.
        for byte in [0x07, 0x08, 0x78, 0x87, 0x88, 0xff] {
            let mut bytes = [byte; 66];
            bytes[..if VERSION == 4 { 1 } else { 34 }].fill(0);
            let e = Scalar::from_bytes(&bytes.into()).unwrap();
            check(e, pk.point() * e);
        }
        if VERSION == 4 {
            check(-Scalar::ONE, -pk.point());
        }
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
        let other = PublicKey::finite(-pk.point()).unwrap().prepare_verifier();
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
