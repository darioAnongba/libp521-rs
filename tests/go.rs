//! Differential tests with a live Go cosigner. Only synthetic inputs
//! cross the pipe. See scripts/check-go.sh for the exact reference pin.
mod v4 {
    use p521_bitcoin::v4 as draft;
    include!("support/peer.rs");

    use p521_bitcoin::compact::CompactSignature;
    use std::{collections::HashMap, path::PathBuf};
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
}

mod v5 {
    use p521_bitcoin::v5 as draft;
    include!("support/peer.rs");
}

mod v6 {
    use p521_bitcoin::v6 as draft;
    include!("support/peer.rs");
}
