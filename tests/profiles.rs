//! Independent fixtures and negative checks for the three wallet domains.
use p521_bitcoin::{Error, compact::CompactSignature, v4, v5, v6};

fn compact(full: &[u8; 132]) -> [u8; 131] {
    CompactSignature::from_signature(full).unwrap().to_bytes()
}

macro_rules! fixtures {
    ($module:ident, $draft:ident, $dir:literal, $secrets:expr, $encode:expr) => {
        mod $module {
            use p521_bitcoin::$draft as draft;
            const SECRETS: [u8; 2] = $secrets;
            const HD: &str = include_str!(concat!("vectors/", $dir, "hd.txt"));
            const ADAPTOR: &str = include_str!(concat!("vectors/", $dir, "adaptor.txt"));

            fn wire(full: &[u8; 132]) -> draft::Signature {
                ($encode)(full)
            }

            mod hd {
                include!("support/hd.rs");
            }

            mod adaptor {
                include!("support/adaptor.rs");
            }

            #[test]
            fn signed_message_and_derivation() {
                let rows = include_str!(concat!("vectors/", $dir, "shake256.txt"));
                let mut key = [0; 66];
                key[65] = 3;
                let sk = draft::SigningKey::from_bytes(&key).unwrap();
                let pk = sk.public_key();
                let mut aux = [0; 32];
                aux[31] = 4;
                let signature = sk.sign(b"libp521", &aux).unwrap();
                let mut actual = String::new();
                let seed: [u8; 64] = std::array::from_fn(|i| i as u8);
                let master = draft::hd::Extended::master(&seed).unwrap();
                let hard = master.child(draft::hd::HARDENED + 7).unwrap();
                let normal = hard.child(42).unwrap();
                for (name, node) in [
                    ("master", &master),
                    ("hardened", &hard),
                    ("normal", &normal),
                ] {
                    actual.push_str(&format!(
                        "{name} {}{}\n",
                        hex::encode(*node.key.to_bytes()),
                        hex::encode(node.chain)
                    ));
                }
                for (name, bytes) in [
                    (
                        "normalPub",
                        &hard.neuter().child(42).unwrap().key.to_bytes()[..],
                    ),
                    ("public", &pk.to_bytes()),
                    ("signature", &signature),
                ] {
                    actual.push_str(&format!("{name} {}\n", hex::encode(bytes)));
                }
                assert_eq!(rows, actual);
            }
        }
    };
}

fixtures!(draft4, v4, "", [5, 7], |full: &[u8; 132]| *full);
fixtures!(draft5, v5, "v5/", [9, 7], super::compact);
fixtures!(draft6, v6, "v6/", [7, 9], super::compact);

#[test]
fn cannot_switch_domains_by_repacking() {
    let key = [1; 66];
    let msg = b"separate the domains";
    let aux = [0; 32];
    let a = v4::SigningKey::from_bytes(&key).unwrap();
    let b = v5::SigningKey::from_bytes(&key).unwrap();
    let c = v6::SigningKey::from_bytes(&key).unwrap();
    let signatures = [
        compact(&a.sign(msg, &aux).unwrap()),
        b.sign(msg, &aux).unwrap(),
        c.sign(msg, &aux).unwrap(),
    ];
    for (i, sig) in signatures.iter().enumerate() {
        let full = CompactSignature::from_bytes(sig).unwrap().to_signature();
        assert_eq!(a.public_key().verify(msg, &full).is_ok(), i == 0);
        assert_eq!(b.public_key().verify(msg, sig).is_ok(), i == 1);
        assert_eq!(c.public_key().verify(msg, sig).is_ok(), i == 2);
    }
    for mut sig in signatures {
        for bit in 2..=6 {
            sig[0] |= 1 << bit;
            assert_eq!(b.public_key().verify(msg, &sig), Err(Error::Point));
            assert_eq!(c.public_key().verify(msg, &sig), Err(Error::Point));
            sig[0] &= !(1 << bit);
        }
        // A canonical point with a response of exactly n must fail parsing.
        let order = hex::decode("01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409").unwrap();
        sig[0] |= 2;
        sig[66..].copy_from_slice(&order[1..]);
        assert_eq!(b.public_key().verify(msg, &sig), Err(Error::Scalar));
        assert_eq!(c.public_key().verify(msg, &sig), Err(Error::Scalar));
    }
}

#[test]
fn reject_cross_draft_envelopes() {
    let seed = [42; 32];
    let a = v4::hd::Node::master(&seed).unwrap();
    let b = v5::hd::Node::master(&seed).unwrap();
    let c = v6::hd::Node::master(&seed).unwrap();
    let envelopes = [a.to_private(), b.to_private(), c.to_private()];
    for (i, raw) in envelopes.iter().enumerate() {
        assert_eq!(raw[4] as usize, i + 4);
        assert_eq!(v4::hd::Node::from_private(raw).is_ok(), i == 0);
        assert_eq!(v5::hd::Node::from_private(raw).is_ok(), i == 1);
        assert_eq!(v6::hd::Node::from_private(raw).is_ok(), i == 2);
        for other in envelopes.iter().skip(i + 1) {
            assert_ne!(raw[16..80], other[16..80]);
            assert_ne!(raw[80..], other[80..]);
        }
    }
}
