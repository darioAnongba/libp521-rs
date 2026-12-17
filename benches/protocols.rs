use criterion::{Criterion, criterion_group, criterion_main};
use p521_bitcoin::{hd::Extended, musig2::Roster};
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
