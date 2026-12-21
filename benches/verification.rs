//! Separate the cost of building a table from using it. The generator
//! table is warm throughout, including the first-use signing benchmark.
use criterion::{BatchSize, Criterion, criterion_group, criterion_main};
use p521::{ProjectivePoint, Scalar, elliptic_curve::Group};
use p521_bitcoin::{PublicKey, SigningKey, hd::Node};
use std::hint::black_box;

fn components(c: &mut Criterion) {
    let node = Node::master(&[42; 32]).unwrap();
    let key = &node.extended().key;
    let public = key.public_key();
    let bytes = public.to_bytes();
    let s = Scalar::from_bytes(&(*key.to_bytes()).into()).unwrap();
    let p = ProjectivePoint::mul_by_generator(&s);
    let e = s * s;
    c.bench_function("point/decode", |b| {
        b.iter(|| PublicKey::from_bytes(black_box(&bytes)).unwrap())
    });
    c.bench_function("point/normalize", |b| b.iter(|| black_box(p).to_affine()));
    c.bench_function("point/generator", |b| {
        b.iter(|| ProjectivePoint::mul_by_generator(black_box(&s)))
    });
    c.bench_function("point/variable", |b| b.iter(|| black_box(p) * black_box(e)));

    // Fresh parent for each call. Do not time import or seed expansion.
    let fresh = || Node::<SigningKey>::master(&[42; 32]).unwrap();
    c.bench_function("first/sign+self-verify", |b| {
        b.iter_batched(
            fresh,
            |n| n.extended().key.sign(&[7; 32], &[0; 32]).unwrap(),
            BatchSize::SmallInput,
        )
    });
    c.bench_function("first/hd-node-private", |b| {
        b.iter_batched(
            fresh,
            |n| n.child(42).unwrap().to_private(),
            BatchSize::SmallInput,
        )
    });
}

macro_rules! draft {
    ($c:expr, $version:ident) => {{
        use p521_bitcoin::$version::hd::Extended;
        let key = Extended::master(&[42; 32]).unwrap().key;
        let pk = key.public_key();
        let msg = [7; 32];
        let sig = key.sign(&msg, &[0; 32]).unwrap();
        let prepared = pk.prepare_verifier();
        let mut group = $c.benchmark_group(stringify!($version));
        group.bench_function("prepare", |b| b.iter(|| black_box(pk).prepare_verifier()));
        group.bench_function("verify", |b| {
            b.iter(|| pk.verify(&msg, black_box(&sig)).unwrap())
        });
        group.bench_function("verify-prepared", |b| {
            b.iter(|| prepared.verify(&msg, black_box(&sig)).unwrap())
        });
        group.finish();
    }};
}

fn verification(c: &mut Criterion) {
    draft!(c, v4);
    draft!(c, v5);
    draft!(c, v6);
}

criterion_group!(benches, components, verification);
criterion_main!(benches);
