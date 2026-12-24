//! Randomized Schnorr batch verification for public inputs only.
use super::{
    Error, Point, PublicKey, Result, Scalar, Signature, challenge, parse_signature,
    transcript::scalar,
};
use p521::elliptic_curve::ops::LinearCombination;

/// A verification equation with its exact message bytes.
#[derive(Clone, Copy)]
pub struct Item<'a> {
    /// Signer's full packed public key, already decoded.
    pub key: PublicKey,
    /// Original message, possibly empty.
    pub message: &'a [u8],
    /// Untrusted packed commitment and response.
    pub signature: &'a Signature,
}

/// Reject an empty batch and verify a singleton directly. Larger batches
/// use fresh OS randomness and one variable-time multiscalar multiplication.
/// Acceptance is probabilistic. Verify separately to locate a bad signature.
pub fn verify(items: &[Item<'_>]) -> Result<()> {
    verify_with(items, |buf| getrandom::fill(buf).map_err(|_| Error::Random))
}

fn verify_with(
    items: &[Item<'_>],
    mut fill: impl FnMut(&mut [u8; 66]) -> Result<()>,
) -> Result<()> {
    match items {
        [] => return Err(Error::Verification),
        [item] => return item.key.verify(item.message, item.signature),
        _ => {}
    }

    // All rows must be fixed before even the first draw.
    let mut rows = Vec::with_capacity(items.len());
    for item in items {
        let (r, s) = parse_signature(item.signature)?;
        let e = challenge(r, item.key, item.message);
        rows.push((r, item.key, s, e));
    }

    let mut sum = Scalar::ZERO;
    let mut terms = Vec::with_capacity(2 * rows.len() + 1);
    for (i, (r, key, s, e)) in rows.into_iter().enumerate() {
        let a = if i == 0 {
            Scalar::ONE
        } else {
            let mut bytes = [0; 66];
            fill(&mut bytes)?;
            coefficient(bytes)?
        };
        sum += a * s;
        terms.extend([(r.point(), a), (key.point(), a * e)]);
    }
    terms.push((Point::GENERATOR, -sum));
    if Point::lincomb_vartime(terms.as_slice()) != Point::IDENTITY {
        return Err(Error::Verification);
    }
    Ok(())
}

fn coefficient(mut bytes: [u8; 66]) -> Result<Scalar> {
    bytes[0] &= 1;
    // Fail closed on a bad source. Never reduce or retry.
    scalar(&bytes)
        .ok()
        .filter(|a| *a != Scalar::ZERO)
        .ok_or(Error::Random)
}

#[cfg(test)]
mod tests {
    use super::super::{SigningKey, encode_expanded, pack, transcript};
    use super::*;

    #[test]
    fn lean_wire_boundaries() {
        for row in include_str!("../../../tests/vectors/wire.txt").lines() {
            let fields: Vec<_> = row.split_whitespace().collect();
            let [input, wide, masked, strict, weight] = fields[..] else {
                panic!("bad vector")
            };
            let bytes: [u8; 66] = hex::decode(input).unwrap().try_into().unwrap();
            assert_eq!(
                hex::encode(transcript::reduce(&bytes).to_bytes()),
                if super::super::VERSION == 6 {
                    masked
                } else {
                    wide
                }
            );
            assert_eq!(scalar(&bytes).is_ok(), strict == "yes");
            let actual = coefficient(bytes)
                .map(|a| hex::encode(a.to_bytes()))
                .unwrap_or_else(|_| "-".into());
            assert_eq!(actual, weight);
        }
    }

    #[test]
    fn draw_schedule_and_rejection() {
        let key = SigningKey::from_bytes(&[1; 66]).unwrap();
        let sig = key.sign(b"", &[0; 32]).unwrap();
        let item = Item {
            key: key.public_key(),
            message: b"",
            signature: &sig,
        };
        verify_with(&[item], |_| panic!()).unwrap();
        let bad = Item {
            signature: &[255; size_of::<Signature>()],
            ..item
        };
        assert!(verify_with(&[item, item, bad], |_| panic!()).is_err());
        for b in [0, 255] {
            assert_eq!(
                verify_with(&[item; 2], |buf| {
                    buf.fill(b);
                    Ok(())
                }),
                Err(Error::Random)
            );
        }
        assert_eq!(
            verify_with(&[item; 2], |_| Err(Error::Random)),
            Err(Error::Random)
        );
        let mut draws = 0;
        verify_with(&[item; 4], |buf| {
            draws += 1;
            buf[0] = 254;
            buf[65] = draws;
            Ok(())
        })
        .unwrap();
        assert_eq!(draws, 3);
    }

    #[test]
    fn unequal_weights_detect_opposite_response_errors() {
        let key = SigningKey::from_bytes(&[1; 66]).unwrap();
        let sig = key.sign(b"batch", &[1; 32]).unwrap();
        let (r, s) = parse_signature(&sig).unwrap();
        let signatures = [s + Scalar::ONE, s - Scalar::ONE].map(|z| pack(&encode_expanded(r, z)));
        let items = signatures.each_ref().map(|signature| Item {
            key: key.public_key(),
            message: b"batch",
            signature,
        });
        assert_eq!(
            verify_with(&items, |b| {
                b[65] = 2;
                Ok(())
            }),
            Err(Error::Verification)
        );
    }
}
