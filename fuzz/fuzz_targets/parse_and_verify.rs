#![no_main]

use libfuzzer_sys::fuzz_target;
use secp521r1::{PublicKey, SecretKey, Signature};

fuzz_target!(|data: &[u8]| {
    // 1. Arbitrary slices into parsers must never panic.
    let _ = PublicKey::from_slice(data);
    let _ = SecretKey::from_slice(data);
    let _ = Signature::from_slice(data);

    if data.len() >= 67 {
        let sec1: &[u8; 67] = data[..67].try_into().unwrap();
        if let Ok(pk) = PublicKey::from_sec1_bytes(sec1) {
            let typed = pk.to_bytes();
            assert_eq!(PublicKey::from_bytes(&typed).unwrap(), pk);
            assert_eq!(pk.to_sec1_bytes(), *sec1);
        }
    }

    // 2. If enough bytes for (pk[66] || sig[131] || msg), direct and prepared verify must agree.
    if data.len() >= 66 + 131 {
        let pk_bytes: &[u8; 66] = data[..66].try_into().unwrap();
        let sig_bytes: &[u8; 131] = data[66..197].try_into().unwrap();
        let msg = &data[197..];
        if let (Ok(pk), Ok(sig)) = (
            PublicKey::from_bytes(pk_bytes),
            Signature::from_bytes(sig_bytes),
        ) {
            let direct = pk.verify(msg, &sig);
            let prepared = pk.prepare_verifier().verify(msg, &sig);
            assert_eq!(direct.is_ok(), prepared.is_ok());
        }
    }
});
