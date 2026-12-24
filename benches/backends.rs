//! Paired differential benchmark of the two complete draft 4 wallets.
//! Run with cargo bench --locked --bench backends. Times are ns per call.
use std::{hint::black_box, time::Instant};

fn time<T>(mut f: impl FnMut(usize) -> T) -> f64 {
    const COUNT: usize = 16;
    let start = Instant::now();
    for i in 0..COUNT {
        black_box(f(black_box(i)));
    }
    start.elapsed().as_secs_f64() * 1e9 / COUNT as f64
}

// Compile exactly the same workload for both APIs. No shared curve state.
macro_rules! sample {
    ($wallet:ident, $round:expr) => {{
        use $wallet::v4::{adaptor::AdaptorSecret, batch, hd::Node, musig2::Roster};
        let root = Node::master(&[42; 32]).unwrap();
        let child = root.child(17).unwrap();
        let key = &root.extended().key;
        let other = &child.extended().key;
        let public = key.public_key();
        let group = Roster::new(&[public, other.public_key()]).unwrap();
        let token = AdaptorSecret::from_bytes(&[1; 66]).unwrap();
        let point = token.point();
        let watch = root.neuter();
        let messages: [[u8; 32]; 16] = std::array::from_fn(|i| [i as u8; 32]);
        let aux = [$round; 32];
        let sigs = messages.map(|m| key.sign(&m, &aux).unwrap());
        let prepared = public.prepare_verifier();
        let items: [_; 8] = std::array::from_fn(|i| batch::Item {
            key: public,
            message: &messages[i],
            signature: &sigs[i],
        });
        let keys: [_; 8] = std::array::from_fn(|i| root.child(i as u32).unwrap());
        let other_sigs: [_; 8] =
            std::array::from_fn(|i| keys[i].extended().key.sign(&messages[i], &aux).unwrap());
        let distinct: [_; 8] = std::array::from_fn(|i| batch::Item {
            key: keys[i].extended().key.public_key(),
            message: &messages[i],
            signature: &other_sigs[i],
        });
        let times = [
            time(|i| key.sign(&messages[i], &aux).unwrap()),
            time(|i| public.verify(&messages[i], &sigs[i]).unwrap()),
            time(|i| prepared.verify(&messages[i], &sigs[i]).unwrap()),
            time(|i| root.child(i as u32).unwrap().to_private()),
            time(|i| watch.child(i as u32).unwrap().to_public()),
            time(|i| key.pre_sign(&messages[i], point, &aux).unwrap().to_bytes()),
            time(|_| batch::verify(&items).unwrap()),
            time(|_| batch::verify(&distinct).unwrap()),
            time(|i| {
                let sessions = [key, other].map(|k| group.start(k, messages[i]).unwrap());
                let pairs = sessions.each_ref().map(|s| s.public_nonce());
                let shares = sessions.map(|s| s.sign(&pairs).unwrap());
                group.combine(&messages[i], &pairs, &shares).unwrap()
            }),
        ];
        (
            times,
            sigs,
            *child.to_private(),
            watch.child(17).unwrap().to_public(),
            group.public_key().to_bytes(),
        )
    }};
}

fn main() {
    let test = std::env::args().any(|arg| arg == "--test");
    println!(
        "round,backend,sign,verify,prepared,private_child,public_child,pre_sign,batch_8,distinct_8,musig"
    );
    for round in 0..if test { 1 } else { 18 } {
        let (a, b);
        if round % 2 == 0 {
            a = sample!(p521_bitcoin, round);
            b = sample!(p521_reference, round);
        } else {
            b = sample!(p521_reference, round);
            a = sample!(p521_bitcoin, round);
        }
        assert_eq!((a.1, a.2, a.3, a.4), (b.1, b.2, b.3, b.4));
        if round >= 2 {
            for (name, times) in [("fastp", a.0), ("RustCrypto", b.0)] {
                print!("{},{name}", round - 1);
                for value in times {
                    print!(",{value:.2}");
                }
                println!();
            }
        }
    }
}
