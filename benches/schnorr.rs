use criterion::{Criterion, criterion_group, criterion_main};
use secp521r1::{PublicKey, SecretKey, batch};
use std::hint::black_box;

fn schnorr_benchmarks(c: &mut Criterion) {
    let mut raw = [0u8; 66];
    raw[65] = 42;
    let sk = SecretKey::from_scalar_bytes(&raw).unwrap();
    let pk = sk.public_key();
    let pk_bytes = pk.to_bytes();
    let msg = [7u8; 32];
    let aux = [0u8; 32];
    let sig = sk.sign_with_aux(&msg, &aux).unwrap();
    let sig_bytes = sig.to_bytes();

    // Verify everything passes before timing.
    pk.verify(&msg, &sig).unwrap();
    let prepared = pk.prepare_verifier();
    prepared.verify(&msg, &sig).unwrap();

    let mut group = c.benchmark_group("secp521r1");

    group.bench_function("pubkey_parse", |b| {
        b.iter(|| PublicKey::from_bytes(black_box(&pk_bytes)).unwrap())
    });

    group.bench_function("verify_cached", |b| {
        b.iter(|| pk.verify(black_box(&msg), black_box(&sig)).unwrap())
    });

    group.bench_function("parse_and_verify", |b| {
        b.iter(|| {
            let k = PublicKey::from_bytes(black_box(&pk_bytes)).unwrap();
            k.verify_bytes(black_box(&msg), black_box(&sig_bytes))
                .unwrap()
        })
    });

    group.bench_function("prepare_verifier", |b| {
        b.iter(|| black_box(pk).prepare_verifier())
    });

    group.bench_function("verify_prepared", |b| {
        b.iter(|| prepared.verify(black_box(&msg), black_box(&sig)).unwrap())
    });

    group.bench_function("sign_and_self_verify", |b| {
        b.iter(|| sk.sign_with_aux(black_box(&msg), black_box(&aux)).unwrap())
    });

    let sk_prep = SecretKey::from_scalar_bytes(&raw).unwrap();
    let _ = sk_prep.prepare_verifier();
    group.bench_function("sign_prepared_self_verify", |b| {
        b.iter(|| {
            sk_prep
                .sign_with_aux(black_box(&msg), black_box(&aux))
                .unwrap()
        })
    });

    // Build 64 realistic synthetic distinct keys (never tiny multiples of G
    // like 1*G, 2*G that collide in linear combinations) for Batch-8 and Batch-64.
    let mut b_pks = Vec::with_capacity(64);
    let mut b_pk_bytes = Vec::with_capacity(64);
    let mut b_msgs = Vec::with_capacity(64);
    let mut b_sigs = Vec::with_capacity(64);
    for i in 0u8..64 {
        // Simple deterministic splitmix64 expansion for synthetic benchmark keys.
        let mut state = 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(u64::from(i) + 1);
        let mut r = [0u8; 66];
        for chunk in r.chunks_mut(8) {
            state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^= z >> 31;
            let bytes = z.to_be_bytes();
            chunk.copy_from_slice(&bytes[..chunk.len()]);
        }
        r[0] &= 1;
        let s = SecretKey::from_scalar_bytes(&r).unwrap();
        let p = s.public_key();
        let m = [i.wrapping_add(1); 32];
        let g = s.sign_with_aux(&m, &[i; 32]).unwrap();
        b_pks.push(p);
        b_pk_bytes.push(p.to_bytes());
        b_msgs.push(m);
        b_sigs.push(g);
    }

    let items_64: Vec<batch::Item<'_>> = (0..64)
        .map(|i| batch::Item {
            key: b_pks[i],
            message: &b_msgs[i],
            signature: &b_sigs[i],
        })
        .collect();
    let encoded_64: Vec<batch::EncodedItem<'_>> = (0..64)
        .map(|i| batch::EncodedItem {
            key: &b_pk_bytes[i],
            message: &b_msgs[i],
            signature: b_sigs[i].as_bytes(),
        })
        .collect();
    batch::verify(&items_64).unwrap();
    batch::verify_encoded(&encoded_64).unwrap();

    group.bench_function("batch_8_distinct_cached", |b| {
        b.iter(|| batch::verify(black_box(&items_64[..8])).unwrap())
    });

    group.bench_function("batch_64_distinct_cached", |b| {
        b.iter(|| batch::verify(black_box(&items_64)).unwrap())
    });

    group.bench_function("batch_64_distinct_encoded", |b| {
        b.iter(|| batch::verify_encoded(black_box(&encoded_64)).unwrap())
    });

    // Same-key Batch-64 (exercises fastp key deduplication).
    let same_sigs: Vec<_> = (0..64)
        .map(|i| sk.sign_with_aux(&b_msgs[i], &[i as u8; 32]).unwrap())
        .collect();
    let same_64: Vec<batch::Item<'_>> = (0..64)
        .map(|i| batch::Item {
            key: pk,
            message: &b_msgs[i],
            signature: &same_sigs[i],
        })
        .collect();
    batch::verify(&same_64).unwrap();

    group.bench_function("batch_64_same_key_cached", |b| {
        b.iter(|| batch::verify(black_box(&same_64)).unwrap())
    });

    group.finish();
}

criterion_group!(benches, schnorr_benchmarks);
criterion_main!(benches);
