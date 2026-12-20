//! Spend coinbases on a fresh, isolated bitcoin-dev #120 regtest chain.
use super::digest::Spend;
use bitcoin::{
    Amount, Block, OutPoint, Script, ScriptBuf, Sequence, TapNodeHash, TapSighashType, Transaction,
    TxIn, TxOut, Witness,
    absolute::LockTime,
    consensus::encode::{deserialize_hex, serialize_hex},
    hashes::Hash,
    opcodes::all::{OP_CHECKSIG, OP_CHECKSIGVERIFY},
    script::{Builder, PushBytes},
    secp256k1::{Keypair, Message, Secp256k1},
    taproot::{LeafVersion::TapScript, TaprootBuilder},
    transaction::Version,
};
use p521_bitcoin::v4::SigningKey;
use serde_json::Value;
use std::{env, process::Command};

fn output(cmd: &mut Command) -> String {
    let out = cmd.output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap().trim().to_owned()
}

fn rpc(args: &[&str]) -> String {
    output(
        Command::new(env::var("P521_CLI").unwrap())
            .arg("-regtest")
            .arg(format!("-datadir={}", env::var("P521_DATA").unwrap()))
            .arg(format!("-rpcport={}", env::var("P521_PORT").unwrap()))
            .args(args),
    )
}

fn mine(script: &Script, count: usize) -> Block {
    let hashes: Value = serde_json::from_str(&rpc(&[
        "generatetodescriptor",
        &count.to_string(),
        &format!("raw({})", script.to_hex_string()),
    ]))
    .unwrap();
    deserialize_hex(&rpc(&[
        "getblock",
        hashes[count - 1].as_str().unwrap(),
        "0",
    ]))
    .unwrap()
}

fn spend(program: &Script) -> (Transaction, TxOut) {
    let block = mine(program, 1);
    let coinbase = &block.txdata[0];
    let prev = coinbase.output[0].clone();
    assert_eq!(prev.script_pubkey, *program);
    let tx = Transaction {
        version: Version::TWO,
        lock_time: LockTime::ZERO,
        input: vec![TxIn {
            previous_output: OutPoint::new(coinbase.compute_txid(), 0),
            sequence: Sequence::MAX,
            ..Default::default()
        }],
        output: vec![TxOut {
            value: prev.value - Amount::from_sat(10_000),
            script_pubkey: program.to_owned(),
        }],
    };
    (tx, prev)
}

fn rejected(tx: &Transaction, reason: &str) {
    let result: Value = serde_json::from_str(&rpc(&[
        "testmempoolaccept",
        &format!(r#"["{}"]"#, serialize_hex(tx)),
    ]))
    .unwrap();
    assert_eq!(result[0]["allowed"], false, "{result}");
    assert!(
        result[0]["reject-reason"]
            .as_str()
            .unwrap()
            .contains(reason),
        "{result}"
    );
}

fn confirm(label: &str, tx: &Transaction, errors: &[&str]) {
    // Change each signature independently, keeping the txid and all prevouts.
    for (index, reason) in errors.iter().enumerate() {
        let mut bad = tx.clone();
        let mut stack = tx.input[0].witness.to_vec();
        stack[index][32] ^= 1;
        bad.input[0].witness = Witness::from_slice(&stack);
        rejected(&bad, reason);
    }
    assert_eq!(
        rpc(&["sendrawtransaction", &serialize_hex(tx)]),
        tx.compute_txid().to_string()
    );
    let block = mine(Script::from_bytes(&[0x51]), 1);
    assert!(
        block.txdata.contains(tx),
        "{label} missing or witness changed"
    );
    println!("{label} confirmed with wtxid {}", tx.compute_wtxid());
}

fn shrincs(args: &[&str]) -> Vec<u8> {
    hex::decode(output(
        Command::new("python3")
            .arg("tests/tapscript/shrincs.py")
            .args(args),
    ))
    .unwrap()
}

fn push_key(builder: Builder, key: &SigningKey) -> Builder {
    let bytes = key.public_key().to_bytes();
    let push: &PushBytes = bytes.as_slice().try_into().unwrap();
    builder.push_slice(push)
}

fn sign(ctx: &Spend, key: &SigningKey, ty: TapSighashType) -> Vec<u8> {
    let digest = ctx.sighash(4, u32::MAX, ty).unwrap();
    let mut sig = key.sign(digest.as_byte_array(), &[0; 32]).unwrap().to_vec();
    if ty != TapSighashType::Default {
        sig.push(ty as u8);
    }
    sig
}

#[test]
#[ignore = "scripts/check-regtest.sh provisions the pinned node"]
fn rust_signed_spends() {
    let secp = Secp256k1::new();
    let ecc = Keypair::from_seckey_slice(&secp, &[7; 32]).unwrap();
    let (xonly, _) = ecc.x_only_public_key();
    let primary = SigningKey::from_bytes(&[1; 66]).unwrap();
    let mut secret = [0; 66];
    secret[65] = 4;
    let backup = SigningKey::from_bytes(&secret).unwrap();
    let leaf = push_key(Builder::new(), &primary)
        .push_opcode(OP_CHECKSIG)
        .into_script();
    let hash_key: [u8; 48] = shrincs(&[]).try_into().unwrap();
    // Fallback requires all three signatures over the same leaf with distinct key versions.
    let first = Builder::new()
        .push_slice(xonly.serialize())
        .push_opcode(OP_CHECKSIGVERIFY);
    let fallback = push_key(first, &backup)
        .push_opcode(OP_CHECKSIGVERIFY)
        .push_slice(hash_key)
        .push_opcode(bitcoin::Opcode::from(0xd2)) // OP_CHECKSHRINCS
        .into_script();
    let a = TapNodeHash::from_script(&leaf, TapScript);
    let b = TapNodeHash::from_script(&fallback, TapScript);
    let root = TapNodeHash::from_node_hashes(a, b);
    let mr = Builder::new()
        .push_int(2)
        .push_slice(root.to_byte_array())
        .into_script();
    let tr = TaprootBuilder::new()
        .add_leaf(0, leaf.clone())
        .unwrap()
        .finalize(&secp, xonly)
        .unwrap();
    let taproot = ScriptBuf::new_p2tr_tweaked(tr.output_key());
    let control = tr
        .control_block(&(leaf.clone(), TapScript))
        .unwrap()
        .serialize();
    let branch = |sibling: TapNodeHash| [&[0xc1][..], sibling.as_byte_array()].concat();

    let (mut normal, prev) = spend(&mr);
    let (mut explicit, tr_prev) = spend(&taproot);
    let (mut mixed, mr_prev) = spend(&mr);
    mine(Script::from_bytes(&[0x51]), 100);
    for (tx, coin, proof, ty) in [
        (&mut normal, prev, branch(b), TapSighashType::Default),
        (&mut explicit, tr_prev, control, TapSighashType::All),
    ] {
        let ctx = Spend {
            tx,
            prev: &[coin],
            input: 0,
            script: &leaf,
            annex: None,
        };
        let sig = sign(&ctx, &primary, ty);
        tx.input[0].witness = Witness::from_slice(&[&sig[..], leaf.as_bytes(), &proof]);
    }
    // At tip 103, policy still treats the key as unknown. At tip 104,
    // admission targets the activation block at height 105.
    let active = || {
        let info: Value = serde_json::from_str(&rpc(&["getdeploymentinfo"])).unwrap();
        let rule = &info["deployments"]["p521"];
        assert_eq!(rule["height"], 105);
        rule["active"].as_bool().unwrap()
    };
    assert!(!active());
    rejected(&normal, "Public key version reserved");
    mine(Script::from_bytes(&[0x51]), 1);
    assert!(active());
    const BAD: &str = "Invalid P-521 signature";
    confirm("P2MR default", &normal, &[BAD]);
    confirm("Taproot ALL", &explicit, &[BAD]);

    let ctx = Spend {
        tx: &mixed,
        prev: &[mr_prev],
        input: 0,
        script: &fallback,
        annex: None,
    };
    let ty = TapSighashType::Default;
    let msg = Message::from_digest(ctx.sighash(0, u32::MAX, ty).unwrap().to_byte_array());
    let k1_sig = secp.sign_schnorr_no_aux_rand(&msg, &ecc);
    let p521_sig = sign(&ctx, &backup, ty);
    let sh_sig = shrincs(&[&hex::encode(
        ctx.sighash(3, u32::MAX, ty).unwrap().as_byte_array(),
    )]);
    mixed.input[0].witness = Witness::from_slice(&[
        &sh_sig[..],
        &p521_sig,
        k1_sig.as_ref(),
        fallback.as_bytes(),
        &branch(a),
    ]);
    confirm(
        "P2MR fallback",
        &mixed,
        &[
            "Invalid SHRINCS signature",
            BAD,
            "Invalid Schnorr signature",
        ],
    );
}
