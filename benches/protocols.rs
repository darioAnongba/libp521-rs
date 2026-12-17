use criterion::{Criterion, criterion_group, criterion_main};
use p521_bitcoin::{
    adaptor::AdaptorSecret,
    batch::{self, Item},
    hd::{Extended, HARDENED},
    musig2::Roster,
};
use std::hint::black_box;

fn protocols(c: &mut Criterion) {
    let root = Extended::master(&[42; 32]).unwrap();
    let other = root.child(1).unwrap();
    let pk = root.key.public_key();
    let msg = [7; 32];
    let sig = root.key.sign(&msg, &[0; 32]).unwrap();
    c.bench_function("schnorr/sign+self-verify", |b| {
        b.iter(|| root.key.sign(black_box(&msg), &[0; 32]).unwrap())
    });
    c.bench_function("schnorr/verify", |b| {
        b.iter(|| pk.verify(&msg, black_box(&sig)).unwrap())
    });
    c.bench_function("hd/normal-private", |b| {
        b.iter(|| root.child(black_box(42)).unwrap())
    });
    c.bench_function("hd/hardened-private", |b| {
        b.iter(|| root.child(black_box(HARDENED + 42)).unwrap())
    });
    let t = AdaptorSecret::from_bytes(&[1; 66]).unwrap().point();
    c.bench_function("adaptor/pre-sign", |b| {
        b.iter(|| root.key.pre_sign(black_box(&msg), t, &[0; 32]).unwrap())
    });
    let messages: [[u8; 32]; 8] = std::array::from_fn(|i| [i as u8; 32]);
    let signatures = messages
        .each_ref()
        .map(|m| root.key.sign(m, &[0; 32]).unwrap());
    let items: [_; 8] = std::array::from_fn(|i| Item {
        key: pk,
        message: &messages[i],
        signature: &signatures[i],
    });
    c.bench_function("batch/verify-8", |b| {
        b.iter(|| batch::verify(black_box(&items)).unwrap())
    });
    let roster = Roster::new(&[pk, other.key.public_key()]).unwrap();
    c.bench_function("musig2/two-party-round", |b| {
        b.iter(|| {
            let sessions = [&root.key, &other.key].map(|k| roster.start(k, msg).unwrap());
            let pairs = sessions.each_ref().map(|s| s.public_nonce());
            let shares = sessions.map(|s| s.sign(&pairs).unwrap());
            roster.combine(&msg, &pairs, &shares).unwrap()
        })
    });
}
criterion_group!(benches, protocols);
criterion_main!(benches);
