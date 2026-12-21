// Compiled only by scripts/compare-c.py in a temporary package.
use criterion::{BatchSize, Bencher, Criterion, criterion_group, criterion_main};
use p521_bitcoin::v4::{
    Signature, SigningKey,
    adaptor::AdaptorSecret,
    batch::{self, Item},
    hd::{HARDENED, Node},
    musig2::Roster,
};
use std::{ffi::c_int, hint::black_box};

type Envelope = [u8; 146];
const COLD: [u32; 1] = [42];
const PATH: [u32; 5] = [HARDENED + 84, HARDENED, HARDENED, 0, 42];
const SIBLINGS: usize = 100;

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
    fn wallet_path(out: *mut Envelope, indices: *const u32, count: usize) -> c_int;
    fn wallet_siblings(out: *mut Envelope, count: u32) -> c_int;
    fn wallet_round(out: &mut Signature, random: &mut [u8; 64]) -> c_int;
}

fn fresh() -> Node<SigningKey> {
    Node::master(&[42; 32]).unwrap()
}

fn walk<const N: usize>(mut parent: Node<SigningKey>, indices: &[u32; N]) -> [Envelope; N] {
    indices.map(|index| {
        parent = parent.child(index).unwrap();
        *parent.to_private()
    })
}

fn c_walk<const N: usize>(indices: &[u32; N]) -> [Envelope; N] {
    let mut out = [[0; 146]; N];
    // SAFETY: both buffers contain N elements and live through this call.
    assert_eq!(
        unsafe { wallet_path(out.as_mut_ptr(), indices.as_ptr(), N) },
        1
    );
    out
}

fn c_siblings() -> [Envelope; SIBLINGS] {
    let mut out = [[0; 146]; SIBLINGS];
    // SAFETY: the output holds exactly one envelope per index.
    assert_eq!(
        unsafe { wallet_siblings(out.as_mut_ptr(), SIBLINGS as u32) },
        1
    );
    out
}

fn pair(
    c: &mut Criterion,
    name: &str,
    mut rust: impl FnMut(&mut Bencher),
    mut native: impl FnMut(&mut Bencher),
    prepared: Option<&mut dyn FnMut(&mut Bencher)>,
) {
    let mut g = c.benchmark_group(name);
    let reverse = std::env::var_os("P521_C_FIRST").is_some();
    if reverse {
        g.bench_function("c", &mut native);
    } else {
        g.bench_function("rust", &mut rust);
    }
    if let Some(prepared) = prepared {
        g.bench_function("prepared", prepared);
    }
    if reverse {
        g.bench_function("rust", &mut rust);
    } else {
        g.bench_function("c", &mut native);
    }
    g.finish();
}

fn path_bench<const N: usize>(c: &mut Criterion, name: &str, indices: &[u32; N]) {
    // Reset Rust's public-key cache without timing master seed expansion.
    // C and Go copy an uncached private root and never retain a point.
    pair(
        c,
        name,
        |b| {
            b.iter_batched(
                fresh,
                |root| walk(root, black_box(indices)),
                BatchSize::SmallInput,
            )
        },
        |b| b.iter(|| c_walk(black_box(indices))),
        None,
    );
}

fn wallets(c: &mut Criterion) {
    let root = fresh();
    let public = root.neuter();
    let other = root.child(1).unwrap();
    let key = &root.extended().key;
    let second = &other.extended().key;
    let pk = key.public_key();
    let members = [pk, second.public_key()];
    let roster = Roster::new(&members).unwrap();
    // Separate objects keep the baseline independent of preparation.
    let prepared = SigningKey::from_bytes(&key.to_bytes()).unwrap();
    let verifier = prepared.prepare_verifier();
    let prepared_roster = Roster::new(&members).unwrap();
    let aggregate = prepared_roster.prepare_verifier();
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
    let siblings = || -> [Envelope; SIBLINGS] {
        std::array::from_fn(|i| {
            root.child(black_box(i as u32))
                .unwrap()
                .neuter()
                .to_public()
        })
    };
    let round = |roster: &Roster| {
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
    let cold = walk(fresh(), &COLD);
    let path = walk(fresh(), &PATH);
    let children = siblings();
    assert!(cold[0] == *private(42), "warm and cold children differ");
    assert!(cold == c_walk(&COLD), "cold child mismatch");
    assert!(path == c_walk(&PATH), "private path mismatch");
    assert!(children == c_siblings(), "public siblings mismatch");
    assert!(children[42] == derive(), "watch-only child mismatch");
    let prepared_sign = || prepared.sign(black_box(&msg), &aux).unwrap();
    let prepared_presign = || {
        prepared
            .pre_sign(black_box(&msg), t, &aux)
            .unwrap()
            .to_bytes()
    };
    assert_eq!(prepared_sign(), sig);
    assert_eq!(prepared_presign(), c_presign());
    let joint_sig = round(&prepared_roster);
    assert_eq!(unsafe { wallet_verify(&joint_sig, 1) }, 1);
    for (joint, public_key, fast, rust, native) in [
        (0, pk, verifier, sig, c_sign()),
        (1, roster.public_key(), aggregate, round(&roster), c_round()),
    ] {
        public_key.verify(&msg, &native).unwrap();
        fast.verify(&msg, &native).unwrap();
        assert_eq!(unsafe { wallet_verify(&rust, joint) }, 1);
        let mut bad = rust;
        bad[131] ^= 1;
        assert!(public_key.verify(&msg, &bad).is_err());
        assert!(fast.verify(&msg, &bad).is_err());
        assert_eq!(unsafe { wallet_verify(&bad, joint) }, 0);
    }

    let go_record = std::env::var_os("P521_GO_RECORD");
    if let Some(record_path) = &go_record {
        // TestWallet writes these fields in order using only synthetic inputs.
        let record = std::fs::read(record_path).unwrap();
        let mut rest = record.as_slice();
        for field in [
            sig.as_slice(),
            &presign(),
            &*private(42),
            &*private(HARDENED + 42),
            &derive(),
            cold.as_flattened(),
            path.as_flattened(),
            children.as_flattened(),
        ] {
            rest = rest.strip_prefix(field).expect("Go wallet output mismatch");
        }
        let joint: &Signature = rest.try_into().expect("wrong Go signature size");
        roster.public_key().verify(&msg, joint).unwrap();
        aggregate.verify(&msg, joint).unwrap();
        assert_eq!(unsafe { wallet_verify(joint, 1) }, 1);
    }

    pair(
        c,
        "schnorr/sign+self-verify",
        |b| b.iter(sign),
        |b| b.iter(c_sign),
        Some(&mut |b| b.iter(prepared_sign)),
    );
    pair(
        c,
        "schnorr/verify",
        |b| b.iter(|| pk.verify(&msg, black_box(&sig)).unwrap()),
        |b| b.iter(|| assert_eq!(unsafe { wallet_verify(black_box(&sig), 0) }, 1)),
        Some(&mut |b| b.iter(|| verifier.verify(&msg, black_box(&sig)).unwrap())),
    );
    pair(
        c,
        "adaptor/pre-sign",
        |b| b.iter(presign),
        |b| b.iter(c_presign),
        Some(&mut |b| b.iter(prepared_presign)),
    );
    pair(
        c,
        "hd/node-normal-private",
        |b| b.iter(|| private(42)),
        |b| b.iter(|| c_private(42)),
        None,
    );
    pair(
        c,
        "hd/node-hardened-private",
        |b| b.iter(|| private(HARDENED + 42)),
        |b| b.iter(|| c_private(HARDENED + 42)),
        None,
    );
    pair(
        c,
        "hd/node-normal-public",
        |b| b.iter(derive),
        |b| b.iter(c_derive),
        None,
    );
    path_bench(c, "hd/cold-private", &COLD);
    path_bench(c, "hd/path-5", &PATH);
    pair(
        c,
        "hd/siblings-100",
        |b| b.iter(siblings),
        |b| b.iter(c_siblings),
        None,
    );
    pair(
        c,
        "musig2/two-party-round",
        |b| b.iter(|| round(&roster)),
        |b| b.iter(c_round),
        Some(&mut |b| b.iter(|| round(&prepared_roster))),
    );
    unsafe { wallet_close() };

    // There is no equivalent C call at this pin.
    if go_record.is_some() {
        let messages: [[u8; 32]; 8] = std::array::from_fn(|i| [i as u8; 32]);
        let signatures = messages.each_ref().map(|m| key.sign(m, &aux).unwrap());
        let items: [_; 8] = std::array::from_fn(|i| Item {
            key: pk,
            message: &messages[i],
            signature: &signatures[i],
        });
        c.benchmark_group("batch/verify-8")
            .bench_function("rust", |b| {
                b.iter(|| batch::verify(black_box(&items)).unwrap())
            });
    }
}

criterion_group!(benches, wallets);
criterion_main!(benches);
