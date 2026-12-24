// Synthetic inputs only. Both sides import a fresh scalar or full node
// inside each cold sample. Seed expansion and curve setup are shared costs
// outside the timed region. Every signing call includes its own self-check.
use hashstone_fastp::{Extra, PrivateNode, SigningKey as FastKey, Work};
use p521_bitcoin::v4::{SigningKey, hd::Node};
use std::{hint::black_box, time::Instant};

const COUNT: usize = 32;
const PATH: [u32; 5] = [0x8000_0054, 0x8000_0000, 0x8000_0000, 0, 42];

fn pair<A, B>(
    round: usize,
    mut old: impl FnMut(usize) -> A,
    mut new: impl FnMut(usize) -> B,
) -> [f64; 2] {
    fn time<T>(f: &mut impl FnMut(usize) -> T) -> f64 {
        let start = Instant::now();
        for i in 0..COUNT {
            black_box(f(black_box(i)));
        }
        start.elapsed().as_secs_f64() * 1e9 / COUNT as f64
    }
    if round.is_multiple_of(2) {
        [time(&mut old), time(&mut new)]
    } else {
        let fast = time(&mut new);
        [time(&mut old), fast]
    }
}

pub fn run(curve: &Extra<'_, 66>, work: &mut Work, test_only: bool) {
    let roots: Vec<_> = (0..COUNT)
        .map(|i| {
            let seed = [i as u8; 32];
            let root = Node::master(&seed).unwrap();
            let mut wallet = PrivateNode::master(&seed).unwrap();
            let raw = root.to_private();
            assert_eq!(wallet.to_private().0, *raw);
            let mut reference = root;
            for index in PATH.into_iter().chain([u32::MAX, 0x7fff_ffff]) {
                reference = reference.child(index).unwrap();
                wallet = wallet.child(curve, work, index).unwrap();
                assert_eq!(wallet.to_private().0, *reference.to_private());
                assert_eq!(
                    wallet.to_public(curve, work).unwrap(),
                    reference.neuter().to_public()
                );
                let msg = vec![i as u8; [0, 1, 32, 135, 136, 137, 1024][i % 7]];
                let aux = [index as u8; 32];
                let signature = wallet.key().sign(curve, work, &msg, &aux).unwrap();
                assert_eq!(
                    signature,
                    reference.extended().key.sign(&msg, &aux).unwrap()
                );
            }
            raw
        })
        .collect();
    eprintln!("224 private child envelopes, public envelopes and signatures matched the v4 wallet");
    let scalar = |i: usize| -> &[u8; 66] { roots[i][80..].try_into().unwrap() };
    let mut old_keys = Vec::new();
    let mut new_keys = Vec::new();
    let message = |i| [i as u8; 32];
    let aux = |i| [!(i as u8); 32];
    for i in 0..COUNT {
        let old = SigningKey::from_bytes(scalar(i)).unwrap();
        let new = FastKey::from_bytes(scalar(i)).unwrap();
        assert_eq!(
            old.sign(&message(i), &aux(i)).unwrap(),
            new.sign(curve, work, &message(i), &aux(i)).unwrap()
        );
        for index in [42, 0x8000_002a] {
            let a = Node::from_private(&roots[i])
                .unwrap()
                .child(index)
                .unwrap()
                .to_private();
            let b = PrivateNode::from_private(&*roots[i])
                .unwrap()
                .child(curve, work, index)
                .unwrap()
                .to_private();
            assert_eq!(*a, b.0);
        }
        old_keys.push(old);
        new_keys.push(new);
    }
    if test_only {
        return;
    }
    println!(
        "round,rust_sign_ns,fastp_sign_ns,rust_reuse_ns,fastp_reuse_ns,rust_normal_ns,fastp_normal_ns,rust_hardened_ns,fastp_hardened_ns,rust_path_ns,fastp_path_ns"
    );
    for round in 0..18 {
        let cold = pair(
            round,
            |i| {
                SigningKey::from_bytes(scalar(i))
                    .unwrap()
                    .sign(&message(i), &aux(i))
                    .unwrap()
            },
            |i| {
                FastKey::from_bytes(scalar(i))
                    .unwrap()
                    .sign(curve, work, &message(i), &aux(i))
                    .unwrap()
            },
        );
        let reuse = pair(
            round,
            |i| old_keys[i].sign(&message(i), &aux(i)).unwrap(),
            |i| new_keys[i].sign(curve, work, &message(i), &aux(i)).unwrap(),
        );
        let mut derive = |indices: &[u32]| {
            pair(
                round,
                |i| {
                    let mut key = Node::from_private(&roots[i]).unwrap();
                    for &index in indices {
                        key = key.child(index).unwrap();
                    }
                    key.to_private()
                },
                |i| {
                    let mut key = PrivateNode::from_private(&*roots[i]).unwrap();
                    for &index in indices {
                        key = key.child(curve, work, index).unwrap();
                    }
                    key.to_private()
                },
            )
        };
        let normal = derive(&[42]);
        let hardened = derive(&[0x8000_002a]);
        let path = derive(&PATH);
        if round >= 2 {
            print!("{}", round - 1);
            for [rust, fast] in [cold, reuse, normal, hardened, path] {
                print!(",{rust:.2},{fast:.2}");
            }
            println!();
        }
    }
}
