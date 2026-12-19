use super::draft::{
    SigningKey,
    adaptor::{AdaptorSecret, PreSignature},
};
use p521_bitcoin::Error;

fn number<const N: usize>(n: u8) -> [u8; N] {
    let mut out = [0; N];
    out[N - 1] = n;
    out
}

#[test]
fn both_commitment_parities() {
    let key = SigningKey::from_bytes(&number(3)).unwrap();
    let pk = key.public_key();
    let msg = b"libp521";
    let mut rows = format!("public {}\n", hex::encode(pk.to_bytes()));
    for (label, n) in ["even", "odd"].into_iter().zip(super::SECRETS) {
        let secret = AdaptorSecret::from_bytes(&number(n)).unwrap();
        let t = secret.point();
        let bytes = key.pre_sign(msg, t, &number(4)).unwrap().to_bytes();
        let pre = PreSignature::from_bytes(&bytes).unwrap();
        pre.verify(pk, msg, t).unwrap();
        // The pre-signature is always expanded, including on compact drafts.
        assert!(pk.verify(msg, &super::wire(&bytes)).is_err());
        let sig = pre.adapt(pk, msg, t, &secret).unwrap();
        pk.verify(msg, &sig).unwrap();
        let extracted = pre.extract(pk, msg, t, &sig).unwrap();
        assert_eq!(*extracted.to_bytes(), number::<66>(n));
        for (field, data) in [
            ("adaptor", &t.to_bytes()[..]),
            ("presignature", &bytes),
            ("signature", &sig),
            ("secret", &*extracted.to_bytes()),
        ] {
            rows.push_str(&format!("{label}.{field} {}\n", hex::encode(data)));
        }
    }
    assert_eq!(rows, super::ADAPTOR);
}

#[test]
fn reject_substituted_inputs() {
    assert!(AdaptorSecret::from_bytes(&[0; 66]).is_err());
    let key = SigningKey::from_bytes(&number(3)).unwrap();
    let pk = key.public_key();
    let [a, b] = [5, 7].map(|n| AdaptorSecret::from_bytes(&number(n)).unwrap());
    let t = a.point();
    let pre = key.pre_sign(b"", t, &number(4)).unwrap();
    let mut sig = pre.adapt(pk, b"", t, &a).unwrap();
    assert!(pre.adapt(pk, b"", t, &b).is_err());
    assert!(pre.adapt(pk, b"", b.point(), &b).is_err());
    assert!(pre.extract(pk, b"wrong", t, &sig).is_err());
    assert!(pre.extract(pk, b"", b.point(), &sig).is_err());
    sig[0] ^= 128;
    assert!(pre.extract(pk, b"", t, &sig).is_err());
    sig[0] ^= 128;
    *sig.last_mut().unwrap() ^= 1;
    assert!(pre.extract(pk, b"", t, &sig).is_err());
    let mut bytes = pre.to_bytes();
    bytes[131] ^= 1;
    assert_eq!(
        PreSignature::from_bytes(&bytes)
            .unwrap()
            .adapt(pk, b"", t, &a),
        Err(Error::Verification)
    );
    bytes[66] = 2;
    assert!(PreSignature::from_bytes(&bytes).is_err());
    bytes[0] |= 2;
    assert!(matches!(
        PreSignature::from_bytes(&bytes),
        Err(Error::Point)
    ));
}
