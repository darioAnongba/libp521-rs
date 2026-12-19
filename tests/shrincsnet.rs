//! Schnorr boundary of shrincsnet/bitcoin-dev#120, commit dce96a5918a795d4e46e14d90bab58685b46ff9e.
//! Both files are unmodified src/test/data fixtures under the adjacent MIT license.
//! These vectors supply message bytes directly. They exercise no Bitcoin script rules.
use p521_bitcoin::v4::{PublicKey, SigningKey};
use serde_json::Value;

fn bytes(row: &Value, field: &str) -> Vec<u8> {
    hex::decode(row[field].as_str().unwrap()).unwrap()
}

fn accepts(row: &Value) -> bool {
    let public = bytes(row, "pubkey");
    let signature = bytes(row, "sig");
    let (Ok(key), Ok(sig)) = (
        public.as_slice().try_into(),
        signature.as_slice().try_into(),
    ) else {
        return false;
    };
    PublicKey::from_bytes(key)
        .and_then(|pk| pk.verify(&bytes(row, "msg"), sig))
        .is_ok()
}

#[test]
fn packed_tapscript_schnorr() {
    let cases: Vec<Value> = serde_json::from_str(include_str!(
        "vectors/shrincsnet/p521_tapscript_schnorr_vectors.json"
    ))
    .unwrap();
    assert_eq!(cases.len(), 19);
    for row in &cases {
        assert_eq!(
            accepts(row),
            row["valid"].as_bool().unwrap(),
            "{}",
            row["comment"]
        );
    }
    // First signing vector specifies secret 3, zero auxiliary data and
    // a zero digest. Compare Rust output directly with the proposed verifier.
    let mut sk = [0; 66];
    sk[65] = 3;
    let signer = SigningKey::from_bytes(&sk).unwrap();
    assert_eq!(bytes(&cases[0], "pubkey"), signer.public_key().to_bytes());
    assert_eq!(
        bytes(&cases[0], "sig"),
        signer.sign(&[0; 32], &[0; 32]).unwrap()
    );
}

#[test]
fn reject_x_only_signatures_even_at_equal_width() {
    let cases: Vec<Value> =
        serde_json::from_str(include_str!("vectors/shrincsnet/p521_schnorr_vectors.json")).unwrap();
    assert_eq!(cases.len(), 64);
    let mut positives = 0;
    for row in cases {
        if row["valid"].as_bool().unwrap() {
            assert!(!accepts(&row), "{}", row["comment"]);
            positives += 1;
        }
    }
    assert_eq!(positives, 34);
}
