#![no_main]

use libfuzzer_sys::fuzz_target;
use secp521r1::{PublicKey, Signature, batch};

fuzz_target!(|data: &[u8]| {
    // Chunk input into (pk[66] || sig[131] || msg_len[1] || msg[..]) records (up to 16 items).
    let mut off = 0usize;
    let mut rows: Vec<([u8; 66], [u8; 131], &[u8])> = Vec::new();
    while rows.len() < 16 && data.len().saturating_sub(off) >= 66 + 131 + 1 {
        let pk: [u8; 66] = data[off..off + 66].try_into().unwrap();
        off += 66;
        let sig: [u8; 131] = data[off..off + 131].try_into().unwrap();
        off += 131;
        let mlen = usize::from(data[off]).min(data.len() - off - 1);
        off += 1;
        let msg = &data[off..off + mlen];
        off += mlen;
        rows.push((pk, sig, msg));
    }
    if rows.is_empty() {
        return;
    }

    let encoded: Vec<batch::EncodedItem<'_>> = rows
        .iter()
        .map(|(pk, sig, msg)| batch::EncodedItem {
            key: pk,
            message: msg,
            signature: sig,
        })
        .collect();
    let batch_ok = batch::verify_encoded(&encoded).is_ok();

    let all_individual_ok = rows.iter().all(|(pk_b, sig_b, msg)| {
        PublicKey::from_bytes(pk_b)
            .and_then(|pk| Signature::from_bytes(sig_b).and_then(|sig| pk.verify(msg, &sig)))
            .is_ok()
    });
    assert_eq!(batch_ok, all_individual_ok);
});
