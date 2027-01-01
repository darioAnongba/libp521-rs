//! Tests the caller-owned `no_std` API (`BaseContext`, `Context`, `Work`,
//! `PreparedKey`, and `verify_batch`), runnable with `--no-default-features`.

use secp521r1::{
    BASE_WORDS, BATCH_ROOM_WORDS, BaseContext, EXTEND_WORDS, SecretKey, VERIFIER_WORDS, Work, batch,
};

#[test]
fn no_std_context_sign_verify_prepared_and_batch() {
    let mut base_words = vec![0u64; BASE_WORDS];
    let mut extend_words = vec![0u64; EXTEND_WORDS];
    let mut key_words = vec![0u64; VERIFIER_WORDS];
    let mut room = vec![0u64; BATCH_ROOM_WORDS];
    let mut work = Box::new(Work::new());

    let base = BaseContext::new(&mut base_words, &mut work).unwrap();
    let ctx = base.extend(&mut extend_words, &mut work).unwrap();

    // Official BIP vector #0.
    let sk_bytes: [u8; 66] = hex::decode(
        "100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008",
    )
    .unwrap()
    .try_into()
    .unwrap();
    let expected_pk: [u8; 66] = hex::decode(
        "080822C40FB6301F7262A8348396B010E25BD4E29D8A9B003E0A8B8A3B05F826298F5BFEA5B8579F49F08B598C1BC8D79E1AB56289B5A6F4040586F9EA54AA78CE68",
    )
    .unwrap()
    .try_into()
    .unwrap();
    let expected_sig: [u8; 131] = hex::decode(
        "1FBFCBAB3BDBF214B230871BADD4B26DC8104724668343E03A52C064F60488ACA40C9E37C7567CDC75D67FA19BDD4A80F2C521903FB9DA9549EA0B05DA99BC7CBB80A7B681FEE4A6D8C2729BF8B615E20CA5EBAD0F16F6515C2A307D2B5771399A7B036A98E9FE8A7B97FDB2B291DE1EF9A2209C2109DC746358EBAD245E1B93A50887",
    )
    .unwrap()
    .try_into()
    .unwrap();

    let sk = SecretKey::from_bytes(&sk_bytes).unwrap();
    let pk = ctx.public_key(&mut work, &sk);
    assert_eq!(pk.to_bytes(), expected_pk);
    assert_eq!(ctx.parse_public_key(&mut work, &expected_pk).unwrap(), pk);

    let msg = [0u8; 32];
    let aux = [0u8; 32];
    let sig = ctx.sign(&mut work, &sk, &msg, &aux).unwrap();
    assert_eq!(sig.to_bytes(), expected_sig);

    ctx.verify(&mut work, &pk, &msg, &sig).unwrap();

    let prepared = ctx.prepare_key_in(&mut work, &mut key_words, pk).unwrap();
    ctx.verify_prepared_key(&mut work, &prepared, &msg, &sig)
        .unwrap();

    // Sign a second message to test non-singleton batch verification in no_std.
    let sig2 = ctx.sign(&mut work, &sk, b"second", &[1; 32]).unwrap();
    ctx.verify_batch(
        &mut work,
        &mut room,
        &[
            batch::Item {
                key: pk,
                message: &msg,
                signature: &sig,
            },
            batch::Item {
                key: pk,
                message: b"second",
                signature: &sig2,
            },
        ],
    )
    .unwrap();

    // Verify rejection of a mismatched message.
    assert!(ctx.verify(&mut work, &pk, b"wrong", &sig).is_err());
    assert!(
        ctx.verify_prepared_key(&mut work, &prepared, b"wrong", &sig)
            .is_err()
    );
}
