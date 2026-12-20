// Compiled only by scripts/compare-c.py in a temporary package.
use criterion::{Criterion, criterion_group, criterion_main};
use p521_bitcoin::v4::{
    Signature, SigningKey,
    adaptor::AdaptorSecret,
    hd::{HARDENED, Node},
    musig2::Roster,
};
use std::{ffi::c_int, hint::black_box};

// All calls below run synchronously on the single Criterion driver
// thread between setup and close. The C fixture never retains a pointer
// into Rust. The fixed-size buffers match wallet.c, including the two
// fresh 32-byte nonce inputs consumed and cleared by wallet_round.
unsafe extern "C" {
    fn wallet_setup() -> c_int;
    fn wallet_close();
    fn wallet_sign(out: &mut Signature) -> c_int;
    fn wallet_verify(sig: &Signature, joint: c_int) -> c_int;
    fn wallet_presign(out: &mut Signature) -> c_int;
    fn wallet_private(out: &mut [u8; 146], index: u32) -> c_int;
    fn wallet_public(out: &mut [u8; 146], index: u32) -> c_int;
    fn wallet_round(out: &mut Signature, random: &mut [u8; 64]) -> c_int;
}

fn pair<R, C>(
    c: &mut Criterion,
    name: &str,
    mut rust: impl FnMut() -> R,
    mut native: impl FnMut() -> C,
) {
    let mut g = c.benchmark_group(name);
    if std::env::var_os("P521_C_FIRST").is_some() {
        g.bench_function("c", |b| b.iter(&mut native));
        g.bench_function("rust", |b| b.iter(&mut rust));
    } else {
        g.bench_function("rust", |b| b.iter(&mut rust));
        g.bench_function("c", |b| b.iter(&mut native));
    }
    g.finish();
}

fn wallets(c: &mut Criterion) {
    let root = Node::<SigningKey>::master(&[42; 32]).unwrap();
    let public = root.neuter();
    let other = root.child(1).unwrap();
    let key = &root.extended().key;
    let second = &other.extended().key;
    let pk = key.public_key();
    let roster = Roster::new(&[pk, second.public_key()]).unwrap();
    let t = AdaptorSecret::from_bytes(&[1; 66]).unwrap().point();
    let msg = [7; 32];
    let aux = [0; 32];
    // SAFETY: the fixture has a single owner, with the lifetime and
    // buffer sizes described at the declarations above.
    assert_eq!(unsafe { wallet_setup() }, 1);

    let sign = || key.sign(black_box(&msg), &aux).unwrap();
    let c_sign = || {
        let mut out = [0; 132];
        assert_eq!(unsafe { wallet_sign(&mut out) }, 1);
        out
    };
    let presign = || key.pre_sign(black_box(&msg), t, &aux).unwrap().to_bytes();
    let c_presign = || {
        let mut out = [0; 132];
        assert_eq!(unsafe { wallet_presign(&mut out) }, 1);
        out
    };
    let private = |index| root.child(black_box(index)).unwrap().to_private();
    let c_private = |index| {
        let mut out = [0; 146];
        assert_eq!(unsafe { wallet_private(&mut out, black_box(index)) }, 1);
        out
    };
    let derive = || public.child(black_box(42)).unwrap().to_public();
    let c_derive = || {
        let mut out = [0; 146];
        assert_eq!(unsafe { wallet_public(&mut out, black_box(42)) }, 1);
        out
    };
    let round = || {
        let sessions = [key, second].map(|k| roster.start(k, msg).unwrap());
        let pairs = sessions.each_ref().map(|s| s.public_nonce());
        let shares = sessions.map(|s| s.sign(&pairs).unwrap());
        roster.combine(&msg, &pairs, &shares).unwrap()
    };
    let c_round = || {
        let mut out = [0; 132];
        let mut random = [0; 64];
        for seed in random.chunks_exact_mut(32) {
            getrandom::fill(seed).unwrap();
        }
        assert_eq!(unsafe { wallet_round(&mut out, &mut random) }, 1);
        out
    };

    // Compare outputs before timing. Never turn either implementation's
    // output into a fixture. Randomized rounds must cross-verify.
    let sig = sign();
    assert_eq!(sig, c_sign());
    assert_eq!(presign(), c_presign());
    assert_eq!(derive(), c_derive());
    for index in [42, HARDENED + 42] {
        assert!(
            *private(index) == c_private(index),
            "private child mismatch"
        );
    }
    for (joint, verifier, rust, native) in [
        (0, pk, sig, c_sign()),
        (1, roster.public_key(), round(), c_round()),
    ] {
        verifier.verify(&msg, &native).unwrap();
        assert_eq!(unsafe { wallet_verify(&rust, joint) }, 1);
        let mut bad = rust;
        bad[131] ^= 1;
        assert!(verifier.verify(&msg, &bad).is_err());
        assert_eq!(unsafe { wallet_verify(&bad, joint) }, 0);
    }

    pair(c, "schnorr/sign+self-verify", sign, c_sign);
    pair(
        c,
        "schnorr/verify",
        || pk.verify(&msg, black_box(&sig)).unwrap(),
        || assert_eq!(unsafe { wallet_verify(black_box(&sig), 0) }, 1),
    );
    pair(c, "adaptor/pre-sign", presign, c_presign);
    pair(
        c,
        "hd/node-normal-private",
        || private(42),
        || c_private(42),
    );
    pair(
        c,
        "hd/node-hardened-private",
        || private(HARDENED + 42),
        || c_private(HARDENED + 42),
    );
    pair(c, "hd/node-normal-public", derive, c_derive);
    pair(c, "musig2/two-party-round", round, c_round);
    unsafe { wallet_close() };
}

criterion_group!(benches, wallets);
criterion_main!(benches);
