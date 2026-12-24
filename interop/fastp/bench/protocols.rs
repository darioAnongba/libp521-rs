// Synthetic keys. Both implementations draw fresh OS randomness for
// every MuSig2 session, including timed iterations.
use super::pair;
use hashstone_fastp::{self as fast, Extra, Work};
use p521_bitcoin::v4 as wallet;
use std::hint::black_box;

fn scalar(n: u8) -> [u8; 66] {
    let mut out = [0; 66];
    out[65] = n;
    out
}

fn cross_check(c: &Extra<'_, 66>, w: &mut Work) {
    for i in 1..=32u8 {
        let secrets = [scalar(i), scalar(65 + i)];
        let a = wallet::SigningKey::from_bytes(&secrets[0]).unwrap();
        let b = fast::SigningKey::from_bytes(&secrets[1]).unwrap();
        let keys = [a.public_key().to_bytes(), b.public_key(c, w).unwrap()];
        let mut r =
            wallet::musig2::Roster::new(&keys.map(|p| wallet::PublicKey::from_bytes(&p).unwrap()))
                .unwrap();
        let mut f = fast::musig2::Roster::new(c, w, keys).unwrap();
        if i % 2 == 0 {
            let tweaks = [scalar(17), scalar(i)];
            r = r.with_tweaks(&tweaks).unwrap();
            f = f.with_tweaks(c, w, &tweaks).unwrap();
        }
        assert_eq!(r.public_key().to_bytes(), *f.public_key());
        let msg = [i; 32];
        let left = r.start(&a, msg).unwrap();
        let right = match i % 3 {
            0 => f.start(c, w, &b, msg, &mut getrandom::SysRng).unwrap(),
            1 => f
                .preprocess(c, w, &b, &mut getrandom::SysRng)
                .unwrap()
                .bind(msg),
            _ => fast::musig2::Reservation::new(c, w, &b, &mut getrandom::SysRng)
                .unwrap()
                .claim(&f)
                .unwrap()
                .bind(msg),
        };
        let pairs = [left.public_nonce(), right.public_nonce()];
        let shares = [
            left.sign(&pairs).unwrap(),
            right.sign(c, w, &pairs).unwrap(),
        ];
        r.verify_share(&msg, &pairs, 1, &shares[1]).unwrap();
        assert!(f.verify_share(c, w, &msg, &pairs, 0, &shares[0]));
        let signed = r.combine(&msg, &pairs, &shares).unwrap();
        assert_eq!(f.combine(c, w, &msg, &pairs, &shares), Some(signed));

        let token = scalar(130 + i);
        let old_t = wallet::adaptor::AdaptorSecret::from_bytes(&token).unwrap();
        let new_t = fast::adaptor::AdaptorSecret::from_bytes(&token).unwrap();
        let tp = old_t.point().to_bytes();
        let t = fast::PublicKey::parse(c, w, &tp).unwrap();
        let pk = fast::PublicKey::parse(c, w, &keys[0]).unwrap();
        let key = fast::SigningKey::from_bytes(&secrets[0]).unwrap();
        let buf = vec![i; [0, 1, 32, 135, 136, 137, 1024][usize::from(i) % 7]];
        let aux = [!i; 32];
        let old = a.pre_sign(&buf, old_t.point(), &aux).unwrap();
        let new = key.pre_sign(c, w, &buf, &t, &aux).unwrap();
        assert_eq!(*new.as_bytes(), old.to_bytes());
        let remote = fast::adaptor::PreSignature::parse(c, w, &old.to_bytes()).unwrap();
        let final_sig = remote.adapt(c, w, &pk, &buf, &t, &new_t).unwrap();
        assert_eq!(
            old.adapt(a.public_key(), &buf, old_t.point(), &old_t)
                .unwrap(),
            final_sig
        );
        assert_eq!(
            remote
                .extract(c, w, &pk, &buf, &t, &final_sig)
                .unwrap()
                .as_bytes(),
            &token
        );
        assert_eq!(
            *old.extract(a.public_key(), &buf, old_t.point(), &final_sig)
                .unwrap()
                .to_bytes(),
            token
        );
    }
    eprintln!("32 mixed MuSig2 rounds and 32 checked adaptor exchanges matched");
}

pub fn run(c: &Extra<'_, 66>, w: &mut Work, test_only: bool) {
    cross_check(c, w);
    if test_only {
        return;
    }
    let secrets = [scalar(3), scalar(5)];
    let old = secrets.map(|d| wallet::SigningKey::from_bytes(&d).unwrap());
    let new = secrets.map(|d| fast::SigningKey::from_bytes(&d).unwrap());
    let keys = old.each_ref().map(|k| k.public_key().to_bytes());
    let build = || {
        wallet::musig2::Roster::new(&keys.map(|p| wallet::PublicKey::from_bytes(&p).unwrap()))
            .unwrap()
    };
    let r = build();
    let f = fast::musig2::Roster::new(c, w, keys).unwrap();
    let pk = fast::PublicKey::parse(c, w, &keys[0]).unwrap();
    let secret = scalar(7);
    let token = wallet::adaptor::AdaptorSecret::from_bytes(&secret).unwrap();
    let point = token.point();
    let packed = point.to_bytes();
    let other = fast::adaptor::AdaptorSecret::from_bytes(&secret).unwrap();
    let tp = fast::PublicKey::parse(c, w, &packed).unwrap();
    let pre = old[0].pre_sign(&[9; 32], point, &[4; 32]).unwrap();
    let parsed = fast::adaptor::PreSignature::parse(c, w, &pre.to_bytes()).unwrap();
    let sig = pre
        .adapt(old[0].public_key(), &[9; 32], point, &token)
        .unwrap();
    println!(
        "round,rust_roster_ns,fastp_roster_ns,rust_musig_ns,fastp_musig_ns,rust_pre_sign_ns,fastp_pre_sign_ns,rust_pre_verify_ns,fastp_pre_verify_ns,rust_adapt_ns,fastp_adapt_ns,rust_extract_ns,fastp_extract_ns"
    );
    for round in 0..18 {
        let roster = pair(
            16,
            round,
            |_| black_box(build()).public_key().to_bytes(),
            |_| *black_box(fast::musig2::Roster::new(c, w, keys).unwrap()).public_key(),
        );
        let musig = pair(
            16,
            round,
            |i| {
                let msg = [i as u8; 32];
                let sessions = old.each_ref().map(|k| r.start(k, msg).unwrap());
                let pairs = sessions
                    .each_ref()
                    .map(wallet::musig2::Session::public_nonce);
                let shares = sessions.map(|s| s.sign(&pairs).unwrap());
                r.combine(&msg, &pairs, &shares).unwrap()
            },
            |i| {
                let msg = [i as u8; 32];
                let sessions = new
                    .each_ref()
                    .map(|k| f.start(c, w, k, msg, &mut getrandom::SysRng).unwrap());
                let pairs = sessions.each_ref().map(fast::musig2::Session::public_nonce);
                let shares = sessions.map(|s| s.sign(c, w, &pairs).unwrap());
                f.combine(c, w, &msg, &pairs, &shares).unwrap()
            },
        );
        let pre_sign = pair(
            16,
            round,
            |i| {
                old[0]
                    .pre_sign(&[i as u8; 32], point, &[round as u8; 32])
                    .unwrap()
                    .to_bytes()
            },
            |i| {
                *new[0]
                    .pre_sign(c, w, &[i as u8; 32], &tp, &[round as u8; 32])
                    .unwrap()
                    .as_bytes()
            },
        );
        let pre_verify = pair(
            16,
            round,
            |_| pre.verify(old[0].public_key(), &[9; 32], point).unwrap(),
            |_| assert!(parsed.verify(c, w, &pk, &[9; 32], &tp)),
        );
        let adapt = pair(
            16,
            round,
            |_| {
                pre.adapt(old[0].public_key(), &[9; 32], point, &token)
                    .unwrap()
            },
            |_| parsed.adapt(c, w, &pk, &[9; 32], &tp, &other).unwrap(),
        );
        let extract = pair(
            16,
            round,
            |_| {
                pre.extract(old[0].public_key(), &[9; 32], point, &sig)
                    .unwrap()
            },
            |_| parsed.extract(c, w, &pk, &[9; 32], &tp, &sig).unwrap(),
        );
        if round >= 2 {
            print!("{}", round - 1);
            for [rust, fast] in [roster, musig, pre_sign, pre_verify, adapt, extract] {
                print!(",{rust:.2},{fast:.2}");
            }
            println!();
        }
    }
}
