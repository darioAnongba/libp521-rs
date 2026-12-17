//! Differential tests with a live Go cosigner. Only synthetic inputs
//! cross the pipe. See scripts/check-go.sh for the exact reference pin.
use p521_bitcoin::{
    PublicKey, SigningKey,
    adaptor::{AdaptorSecret, PreSignature},
    batch::{self, Item},
    compact::CompactSignature,
    hd::{Extended, HARDENED},
    musig2::{Reservation, Roster},
};
use std::{
    collections::HashMap,
    io::{Read, Write},
    path::PathBuf,
    process::{Command, Stdio},
};

fn read<const N: usize>(peer: &mut impl Read) -> [u8; N] {
    let mut data = [0; N];
    peer.read_exact(&mut data).unwrap();
    data
}

fn scalar(n: u8) -> [u8; 66] {
    let mut bytes = [0; 66];
    bytes[65] = n;
    bytes
}

#[test]
#[ignore = "requires the pinned Go peer, run scripts/check-go.sh"]
fn differential() {
    let mut peer = Command::new(std::env::var_os("P521_GO_PEER").expect("missing Go peer"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut send = peer.stdin.take().unwrap();
    let mut recv = peer.stdout.take().unwrap();
    for id in 0..=32 {
        compare(id, &mut send, &mut recv);
    }
    compare_parsers(&mut send, &mut recv);
    drop(send);
    assert!(peer.wait().unwrap().success());
}

fn compare(id: u8, send: &mut impl Write, recv: &mut impl Read) {
    eprintln!("differential case {id}");
    let seed: Vec<_> = (0..32 + id)
        .map(|x| x.wrapping_mul(37).wrapping_add(id))
        .collect();
    let index = match id {
        0 => 0,
        1 => HARDENED - 1,
        _ => u32::from(id) * 0x030201,
    };
    let hard = index | HARDENED;
    let lengths = [
        0, 1, 31, 32, 33, 65, 66, 67, 127, 135, 136, 137, 271, 272, 273, 1024,
    ];
    let len: u16 = lengths[usize::from(id) % lengths.len()];
    let msg: Vec<_> = (0..len).map(|x| (x as u8) ^ id).collect();
    let aux = [id; 32];
    let digest = [id + 100; 32];
    let secret = AdaptorSecret::from_bytes(&scalar(id + 70)).unwrap();
    for buf in [
        &[id][..],
        &seed,
        &hard.to_be_bytes(),
        &index.to_be_bytes(),
        &len.to_be_bytes(),
        &msg,
        &aux,
        &digest,
        &*secret.to_bytes(),
    ] {
        send.write_all(buf).unwrap();
    }
    let root = Extended::master(&seed).unwrap();
    let parent = root.child(hard).unwrap();
    let child = parent.child(index).unwrap();
    for node in [&root, &parent, &child] {
        assert_eq!(*node.key.to_bytes(), read(recv));
        assert_eq!(node.chain, read(recv));
    }
    let watch = parent.neuter().child(index).unwrap();
    let pk = child.key.public_key();
    assert_eq!(watch.key, pk);
    assert_eq!(pk.to_bytes(), read(recv));
    assert_eq!(watch.chain, read(recv));

    let sig = child.key.sign(&msg, &aux).unwrap();
    let t = secret.point();
    let pre = child.key.pre_sign(&msg, t, &aux).unwrap();
    let completed = pre.adapt(pk, &msg, t, &secret).unwrap();
    assert_eq!(sig, read(recv));
    assert_eq!(pre.to_bytes(), read(recv));
    assert_eq!(completed, read(recv));
    assert_eq!(
        *pre.extract(pk, &msg, t, &completed).unwrap().to_bytes(),
        read(recv)
    );
    let mut items = [&sig, &completed].map(|signature| Item {
        key: pk,
        message: &msg,
        signature,
    });
    batch::verify(&items).unwrap();
    let changed = [&[1][..], &msg].concat();
    items[0].message = &changed;
    assert!(batch::verify(&items).is_err());

    let keys = [pk, parent.key.public_key()];
    let mut roster = if id % 4 >= 2 {
        Roster::sorted(&keys)
    } else {
        Roster::new(&keys)
    }
    .unwrap();
    if id % 2 == 1 {
        roster = roster.with_tweaks(&[scalar(id), scalar(17)]).unwrap();
    }
    assert_eq!(roster.public_key().to_bytes(), read(recv));
    let session = match id % 3 {
        0 => roster.start(&child.key, digest).unwrap(),
        1 => roster.preprocess(&child.key).unwrap().bind(digest),
        _ => Reservation::new(&child.key)
            .unwrap()
            .claim(&roster)
            .unwrap()
            .bind(digest),
    };
    let own = roster.signing_keys().position(|key| key == pk).unwrap();
    let mut pairs = [[0; 132]; 2];
    pairs[own] = session.public_nonce();
    send.write_all(&pairs[own]).unwrap();
    pairs[1 - own] = read(recv);
    let mut shares = [[0; 66]; 2];
    shares[own] = session.sign(&pairs).unwrap();
    send.write_all(&shares[own]).unwrap();
    shares[1 - own] = read(recv);
    roster
        .verify_share(&digest, &pairs, 1 - own, &shares[1 - own])
        .unwrap();
    let combined = roster.combine(&digest, &pairs, &shares).unwrap();
    assert_eq!(combined, read(recv));
    let compact = CompactSignature::from_signature(&combined).unwrap();
    assert_eq!(
        CompactSignature::from_bytes(&compact.to_bytes())
            .unwrap()
            .to_signature(),
        combined
    );
}

// Sweep all first bytes, small X coordinates and the Lean boundaries.
// Zero, in particular, has different validity rules in all three roles.
fn compare_parsers(send: &mut impl Write, recv: &mut impl Read) {
    let headers = (0..=255).map(|b| {
        let mut x = [0; 66];
        x[0] = b;
        x
    });
    let small = (0..=255).map(scalar);
    let boundaries = include_str!("vectors/wire.txt").lines().map(|line| {
        hex::decode(line.split_whitespace().next().unwrap())
            .unwrap()
            .try_into()
            .unwrap()
    });
    let mut prime = [255; 66];
    prime[0] = 1;
    for bytes in headers.chain(small).chain(boundaries).chain([prime]) {
        send.write_all(&[255]).unwrap();
        send.write_all(&bytes).unwrap();
        let [flags] = read(recv);
        let point = PublicKey::from_bytes(&bytes);
        let mut sig = [0; 132];
        sig[66..].copy_from_slice(&bytes);
        assert_eq!(point.is_ok(), flags & 1 != 0, "point {bytes:?}");
        assert_eq!(
            SigningKey::from_bytes(&bytes).is_ok(),
            flags & 2 != 0,
            "key {bytes:?}"
        );
        assert_eq!(
            PreSignature::from_bytes(&sig).is_ok(),
            flags & 4 != 0,
            "response {bytes:?}"
        );
        if let Ok(point) = point {
            assert_eq!(point.to_bytes(), bytes);
            assert_eq!(point.to_bytes(), read(recv));
            assert_eq!(point.to_compressed(), read(recv));
            assert_eq!(
                PublicKey::from_compressed(&point.to_compressed()).unwrap(),
                point
            );
        }
    }
}

// Mirror libp521's TestProfileSeparation. A parseable signature from
// another draft must fail even if the verifier restores the original Y.
#[test]
#[ignore = "requires upstream legacy vectors, run scripts/check-go.sh"]
fn profile_separation() {
    let dir = PathBuf::from(std::env::var_os("P521_REFERENCE").unwrap()).join("testdata");
    let key = |n| SigningKey::from_bytes(&scalar(n)).unwrap().public_key();
    let current = key(3);
    let valid = SigningKey::from_bytes(&scalar(3))
        .unwrap()
        .sign(b"libp521", &[0; 32])
        .unwrap();
    let control = Item {
        key: current,
        message: b"libp521",
        signature: &valid,
    };
    batch::verify(&[control, control]).unwrap();
    let aggregate = Roster::new(&[current, key(5)]).unwrap().public_key();
    let seed: [u8; 64] = std::array::from_fn(|i| i as u8);
    let root = Extended::master(&seed).unwrap();
    for profile in ["", "draw66", "packed"] {
        let file = std::fs::read_to_string(dir.join(profile).join("shake256.txt")).unwrap();
        let rows: HashMap<_, _> = file
            .lines()
            .map(|line| {
                let (name, value) = line.split_once(' ').unwrap();
                (name, hex::decode(value).unwrap())
            })
            .collect();
        let mut expected = current.to_bytes();
        if profile != "packed" {
            expected[0] &= 1;
        }
        assert_eq!(expected.as_slice(), rows["public"]);
        let original = PublicKey::from_bytes(&expected).unwrap();
        let signature = rows["signature"].as_slice().try_into().unwrap();
        CompactSignature::from_signature(signature).unwrap();
        for pk in [original, current] {
            assert!(pk.verify(b"libp521", signature).is_err());
            let item = Item {
                key: pk,
                message: b"libp521",
                signature,
            };
            assert!(batch::verify(&[control, item]).is_err());
        }
        let master = &rows["master"];
        assert_eq!(master.len(), 130);
        assert_ne!(*root.key.to_bytes(), master[..66]);
        assert_ne!(root.chain, master[66..]);
        assert_eq!(rows["aggregate"].len(), 66);
        assert_ne!(aggregate.to_bytes().as_slice(), rows["aggregate"]);
    }
}
