use secp521r1::{
    NonceXof, PublicKey, SecretKey, Signature,
    adaptor::{AdaptorSecret, PreSignature},
    batch::{self, EncodedItem, Item},
    hd::Extended,
    musig2::Roster,
};
use std::io::{self, BufRead, Write};

fn decode_hex(s: &str) -> Result<Vec<u8>, String> {
    if !s.len().is_multiple_of(2) {
        return Err(format!("odd hex length: {}", s.len()));
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let val = |c: u8| -> Result<u8, String> {
        match c {
            b'0'..=b'9' => Ok(c - b'0'),
            b'a'..=b'f' => Ok(c - b'a' + 10),
            b'A'..=b'F' => Ok(c - b'A' + 10),
            _ => Err(format!("invalid hex char: {}", c as char)),
        }
    };
    for pair in bytes.chunks_exact(2) {
        out.push((val(pair[0])? << 4) | val(pair[1])?);
    }
    Ok(out)
}

fn decode_arr<const N: usize>(s: &str) -> Result<[u8; N], String> {
    let v = decode_hex(s)?;
    v.try_into()
        .map_err(|v: Vec<u8>| format!("expected {N} bytes, got {}", v.len()))
}

fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn parse_xof(name: &str) -> Result<NonceXof, String> {
    match name {
        "xSHA256" => Ok(NonceXof::XSha256),
        "cSHAKE128" => Ok(NonceXof::CShake128),
        "SHAKE128" => Ok(NonceXof::Shake128),
        _ => Err(format!("unknown xof: {name}")),
    }
}

fn handle_sign(parts: &[&str]) -> String {
    if parts.len() != 5 {
        return "ERR bad_args".into();
    }
    let Ok(xof) = parse_xof(parts[1]) else {
        return "ERR bad_xof".into();
    };
    let Ok(sk_bytes) = decode_arr::<66>(parts[2]) else {
        return "ERR bad_sk_hex".into();
    };
    let Ok(aux) = decode_arr::<32>(parts[3]) else {
        return "ERR bad_aux_hex".into();
    };
    let msg = if parts[4] == "-" {
        Vec::new()
    } else {
        match decode_hex(parts[4]) {
            Ok(m) => m,
            Err(_) => return "ERR bad_msg_hex".into(),
        }
    };
    let Ok(sk) = SecretKey::from_bytes(&sk_bytes) else {
        return "ERR invalid_sk".into();
    };
    let pk = sk.public_key();
    match sk.sign_with_xof(&msg, &aux, xof) {
        Ok(sig) => format!(
            "OK {} {}",
            encode_hex(&pk.to_bytes()),
            encode_hex(sig.as_bytes())
        ),
        Err(e) => format!("ERR {e:?}"),
    }
}

fn handle_verify(parts: &[&str]) -> String {
    if parts.len() != 4 {
        return "ERR bad_args".into();
    }
    let Ok(pk_bytes) = decode_arr::<66>(parts[1]) else {
        return "ERR bad_pk_hex".into();
    };
    let msg = if parts[2] == "-" {
        Vec::new()
    } else {
        match decode_hex(parts[2]) {
            Ok(m) => m,
            Err(_) => return "ERR bad_msg_hex".into(),
        }
    };
    let Ok(sig_bytes) = decode_arr::<131>(parts[3]) else {
        return "ERR bad_sig_hex".into();
    };
    let Ok(pk) = PublicKey::from_bytes(&pk_bytes) else {
        return "ERR invalid_pk".into();
    };
    let Ok(sig) = Signature::from_bytes(&sig_bytes) else {
        return "ERR invalid_sig".into();
    };
    let direct = pk.verify(&msg, &sig);
    let prepared = pk.prepare_verifier().verify(&msg, &sig);
    if direct.is_ok() != prepared.is_ok() {
        return "ERR verify_prepared_mismatch".into();
    }
    match direct {
        Ok(()) => "OK".into(),
        Err(e) => format!("ERR {e:?}"),
    }
}

fn handle_batch(count: usize, lines: &mut impl Iterator<Item = io::Result<String>>) -> String {
    let mut raw_rows: Vec<([u8; 66], Vec<u8>, [u8; 131])> = Vec::with_capacity(count);
    for _ in 0..count {
        let Some(Ok(line)) = lines.next() else {
            return "ERR unexpected_eof".into();
        };
        let p: Vec<&str> = line.split_whitespace().collect();
        if p.len() != 3 {
            return "ERR bad_batch_row".into();
        }
        let Ok(pk_bytes) = decode_arr::<66>(p[0]) else {
            return "ERR bad_pk_hex".into();
        };
        let msg = if p[1] == "-" {
            Vec::new()
        } else {
            match decode_hex(p[1]) {
                Ok(m) => m,
                Err(_) => return "ERR bad_msg_hex".into(),
            }
        };
        let Ok(sig_bytes) = decode_arr::<131>(p[2]) else {
            return "ERR bad_sig_hex".into();
        };
        raw_rows.push((pk_bytes, msg, sig_bytes));
    }

    let encoded_items: Vec<EncodedItem<'_>> = raw_rows
        .iter()
        .map(|(pk, msg, sig)| EncodedItem {
            key: pk,
            message: msg,
            signature: sig,
        })
        .collect();
    let encoded_res = batch::verify_encoded(&encoded_items);

    let mut decoded: Vec<(PublicKey, usize, Signature)> = Vec::with_capacity(count);
    for (idx, (pk_b, _, sig_b)) in raw_rows.iter().enumerate() {
        let Ok(pk) = PublicKey::from_bytes(pk_b) else {
            return if encoded_res.is_err() {
                "ERR invalid_pk".into()
            } else {
                "ERR encoded_decoded_mismatch".into()
            };
        };
        let Ok(sig) = Signature::from_bytes(sig_b) else {
            return if encoded_res.is_err() {
                "ERR invalid_sig".into()
            } else {
                "ERR encoded_decoded_mismatch".into()
            };
        };
        decoded.push((pk, idx, sig));
    }
    let items: Vec<Item<'_>> = decoded
        .iter()
        .map(|(pk, idx, sig)| Item {
            key: *pk,
            message: &raw_rows[*idx].1,
            signature: sig,
        })
        .collect();
    let decoded_res = batch::verify(&items);
    if decoded_res.is_ok() != encoded_res.is_ok() {
        return "ERR encoded_decoded_mismatch".into();
    }
    match decoded_res {
        Ok(()) => "OK".into(),
        Err(e) => format!("ERR {e:?}"),
    }
}

fn handle_adaptor(parts: &[&str]) -> String {
    // adaptor <sk_raw66> <t_raw66> <aux32> <msg>
    if parts.len() != 5 {
        return "ERR bad_args".into();
    }
    let Ok(sk_raw) = decode_arr::<66>(parts[1]) else {
        return "ERR bad_sk".into();
    };
    let Ok(t_raw) = decode_arr::<66>(parts[2]) else {
        return "ERR bad_t".into();
    };
    let Ok(aux) = decode_arr::<32>(parts[3]) else {
        return "ERR bad_aux".into();
    };
    let msg = if parts[4] == "-" {
        Vec::new()
    } else {
        match decode_hex(parts[4]) {
            Ok(m) => m,
            Err(_) => return "ERR bad_msg".into(),
        }
    };
    let Ok(sk) = SecretKey::from_scalar_bytes(&sk_raw) else {
        return "ERR invalid_sk".into();
    };
    let Ok(t) = AdaptorSecret::from_scalar_bytes(&t_raw) else {
        return "ERR invalid_t".into();
    };
    let pk = sk.public_key();
    let t_pt = t.point();
    let Ok(pre) = sk.pre_sign(&msg, t_pt, &aux) else {
        return "ERR pre_sign".into();
    };
    let pre_bytes = pre.to_bytes();
    let Ok(pre2) = PreSignature::from_bytes(&pre_bytes) else {
        return "ERR pre_parse".into();
    };
    if pre2.verify(pk, &msg, t_pt).is_err() {
        return "ERR pre_verify".into();
    }
    let Ok(sig) = pre2.adapt(pk, &msg, t_pt, &t) else {
        return "ERR adapt".into();
    };
    let Ok(extracted) = pre2.extract(pk, &msg, t_pt, &sig) else {
        return "ERR extract".into();
    };
    format!(
        "OK {} {} {} {} {}",
        encode_hex(&pk.to_bytes()),
        encode_hex(&t_pt.to_bytes()),
        encode_hex(&pre_bytes),
        encode_hex(sig.as_bytes()),
        encode_hex(&*extracted.to_scalar_bytes())
    )
}

fn handle_hd(parts: &[&str]) -> String {
    // hd <seed> <idx1> <idx2>
    if parts.len() != 4 {
        return "ERR bad_args".into();
    }
    let Ok(seed) = decode_hex(parts[1]) else {
        return "ERR bad_seed".into();
    };
    let (Ok(idx1), Ok(idx2)) = (parts[2].parse::<u32>(), parts[3].parse::<u32>()) else {
        return "ERR bad_idx".into();
    };
    let Ok(master) = Extended::<SecretKey>::master(&seed) else {
        return "ERR master".into();
    };
    let Ok(c1) = master.child(idx1) else {
        return "ERR child1".into();
    };
    let Ok(c2) = c1.child(idx2) else {
        return "ERR child2".into();
    };
    let pub_c2 = c1.neuter().child(idx2).map(|x| x.key.to_bytes());
    let pub_c2_hex = match pub_c2 {
        Ok(b) => encode_hex(&b),
        Err(_) => "-".into(),
    };
    format!(
        "OK {} {} {} {} {} {} {}",
        encode_hex(&*master.key.to_scalar_bytes()),
        encode_hex(&master.chain),
        encode_hex(&*c1.key.to_scalar_bytes()),
        encode_hex(&c1.chain),
        encode_hex(&*c2.key.to_scalar_bytes()),
        encode_hex(&c2.chain),
        pub_c2_hex
    )
}

fn handle_musig2(parts: &[&str]) -> String {
    // musig2 <msg32> <tweak66_or_-> <sk1> <sk2> <fresh1> <fresh2>
    if parts.len() != 7 {
        return "ERR bad_args".into();
    }
    let Ok(msg) = decode_arr::<32>(parts[1]) else {
        return "ERR bad_msg".into();
    };
    let tweak = if parts[2] == "-" {
        None
    } else {
        match decode_arr::<66>(parts[2]) {
            Ok(t) => Some(t),
            Err(_) => return "ERR bad_tweak".into(),
        }
    };
    let (Ok(sk1_b), Ok(sk2_b)) = (decode_arr::<66>(parts[3]), decode_arr::<66>(parts[4])) else {
        return "ERR bad_sk".into();
    };
    let (Ok(f1), Ok(f2)) = (decode_arr::<32>(parts[5]), decode_arr::<32>(parts[6])) else {
        return "ERR bad_fresh".into();
    };
    let (Ok(sk1), Ok(sk2)) = (
        SecretKey::from_scalar_bytes(&sk1_b),
        SecretKey::from_scalar_bytes(&sk2_b),
    ) else {
        return "ERR invalid_sk".into();
    };
    let mut roster = match Roster::new(&[sk1.public_key(), sk2.public_key()]) {
        Ok(r) => r,
        Err(_) => return "ERR roster".into(),
    };
    if let Some(t) = tweak {
        roster = match roster.with_tweaks(&[t]) {
            Ok(r) => r,
            Err(_) => return "ERR tweak".into(),
        };
    }
    let Ok(s1) = roster.start_with_entropy(&sk1, msg, &f1) else {
        return "ERR start1".into();
    };
    let Ok(s2) = roster.start_with_entropy(&sk2, msg, &f2) else {
        return "ERR start2".into();
    };
    let pairs = [s1.public_nonce(), s2.public_nonce()];
    let (Ok(sh1), Ok(sh2)) = (s1.sign(&pairs), s2.sign(&pairs)) else {
        return "ERR sign".into();
    };
    let Ok(sig) = roster.combine(&msg, &pairs, &[sh1, sh2]) else {
        return "ERR combine".into();
    };
    format!(
        "OK {} {} {} {}",
        encode_hex(&roster.public_key().to_bytes()),
        encode_hex(&pairs[0]),
        encode_hex(&pairs[1]),
        encode_hex(sig.as_bytes())
    )
}

fn main() {
    let stdin = io::stdin();
    let mut stdout = io::stdout().lock();
    let mut lines = stdin.lock().lines();
    while let Some(Ok(line)) = lines.next() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let parts: Vec<&str> = trimmed.split_whitespace().collect();
        let reply = match parts[0] {
            "sign" => handle_sign(&parts),
            "verify" => handle_verify(&parts),
            "batch" => {
                if parts.len() != 2 {
                    "ERR bad_args".into()
                } else if let Ok(n) = parts[1].parse::<usize>() {
                    handle_batch(n, &mut lines)
                } else {
                    "ERR bad_count".into()
                }
            }
            "adaptor" => handle_adaptor(&parts),
            "hd" => handle_hd(&parts),
            "musig2" => handle_musig2(&parts),
            "quit" => break,
            other => format!("ERR unknown_cmd {other}"),
        };
        writeln!(stdout, "{reply}").unwrap();
        stdout.flush().unwrap();
    }
}
