//! Replay only the script subset used by shrincsnet/bitcoin-dev#120 at
//! dce96a5918a795d4e46e14d90bab58685b46ff9e. The original witness and
//! prevouts determine the digest. No expected digest comes from this crate.
#[path = "tapscript/sighash.rs"]
mod digest;
#[path = "tapscript/regtest.rs"]
mod regtest;
use bitcoin::{
    Script, TapLeafHash, TapNodeHash, TapSighashType, Transaction, TxOut, Witness,
    consensus::deserialize,
    hashes::Hash,
    opcodes::all::*,
    script::Instruction::{Op, PushBytes},
    secp256k1::{Message, Secp256k1, XOnlyPublicKey, schnorr::Signature},
    sighash::{Prevouts, SighashCache},
    taproot::{ControlBlock, LeafVersion},
};
use digest::Spend;
use p521_bitcoin::v4::PublicKey;
use serde_json::Value;

fn unhex(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap()).unwrap()
}

fn check(ctx: &Spend, pk: &[u8], wire: &[u8], pos: u32) -> Result<(), &'static str> {
    let Spend {
        tx,
        prev,
        input,
        script,
        annex,
    } = *ctx;
    if pk.len() == 32 {
        // The only 32-byte key in these fixtures is BIP340 with default sighash.
        assert_eq!(wire.len(), 64);
        assert!(annex.is_none());
        assert_eq!(pos, u32::MAX);
        let leaf = TapLeafHash::from_script(script, LeafVersion::TapScript);
        let hash = SighashCache::new(tx)
            .taproot_script_spend_signature_hash(
                input,
                &Prevouts::All(prev),
                leaf,
                TapSighashType::Default,
            )
            .unwrap();
        let msg = Message::from_digest(hash.to_byte_array());
        let sig = Signature::from_slice(wire).unwrap();
        let key = XOnlyPublicKey::from_slice(pk).unwrap();
        return Secp256k1::verification_only()
            .verify_schnorr(&sig, &msg, &key)
            .map_err(|_| "BIP340 signature");
    }
    assert_eq!(pk.len(), 66);
    let ty = match wire.len() {
        132 => TapSighashType::Default,
        133 if wire[132] != 0 => {
            TapSighashType::from_consensus_u8(wire[132]).map_err(|_| "unknown hash type")?
        }
        133 => return Err("explicit default"),
        _ => return Err("length"),
    };
    let digest = ctx.sighash(4, pos, ty)?;
    let key = PublicKey::from_bytes(pk.try_into().unwrap()).map_err(|_| "point")?;
    key.verify(digest.as_byte_array(), wire[..132].try_into().unwrap())
        .map_err(|_| "signature")
}

// Only the encodings and operations exercised by the pinned 49 fixtures.
// Unrecognized shapes panic instead of counting as expected rejections.
fn number(n: u8) -> Vec<u8> {
    if n == 0 { vec![] } else { vec![n] }
}

fn small(bytes: Vec<u8>) -> u8 {
    match bytes.as_slice() {
        [] => 0,
        [n @ 1..=3] => *n,
        _ => panic!("unexpected number"),
    }
}

fn run(
    ctx: &Spend,
    active: bool,
    mut stack: Vec<Vec<u8>>,
    mut budget: usize,
) -> Result<(), &'static str> {
    let mut pos = u32::MAX;
    for (i, ins) in ctx.script.instructions().enumerate() {
        match ins.unwrap() {
            PushBytes(data) => stack.push(data.as_bytes().to_vec()),
            Op(OP_CODESEPARATOR) => pos = i.try_into().unwrap(),
            Op(OP_DROP) => {
                stack.pop().unwrap();
            }
            Op(OP_2DUP) => stack.extend_from_within(stack.len() - 2..),
            Op(OP_VERIFY) => {
                if small(stack.pop().unwrap()) == 0 {
                    return Err("verify");
                }
            }
            Op(OP_NOT) => {
                let n = small(stack.pop().unwrap());
                stack.push(number((n == 0) as u8));
            }
            Op(OP_NUMEQUAL) => {
                let b = small(stack.pop().unwrap());
                let a = small(stack.pop().unwrap());
                stack.push(number((a == b) as u8));
            }
            Op(op @ (OP_PUSHNUM_1 | OP_PUSHNUM_2 | OP_PUSHNUM_3)) => {
                stack.push(number(op.to_u8() - 0x50))
            }
            Op(op @ (OP_CHECKSIG | OP_CHECKSIGVERIFY | OP_CHECKSIGADD)) => {
                let pk = stack.pop().unwrap();
                assert!(matches!(pk.len(), 32 | 66));
                let n = if op == OP_CHECKSIGADD {
                    small(stack.pop().unwrap())
                } else {
                    0
                };
                let sig = stack.pop().unwrap();
                let present = !sig.is_empty();
                if present {
                    let p521 = pk.len() == 66 && active;
                    budget = budget
                        .checked_sub(if p521 { 201 } else { 50 })
                        .ok_or("budget")?;
                    if p521 || pk.len() == 32 {
                        check(ctx, &pk, &sig, pos)?;
                    }
                }
                if op == OP_CHECKSIGVERIFY {
                    if !present {
                        return Err("CHECKSIGVERIFY");
                    }
                } else {
                    stack.push(number(n + u8::from(present)));
                }
            }
            other => panic!("unsupported {other:?}"),
        }
    }
    assert_eq!(stack.len(), 1);
    if small(stack.pop().unwrap()) != 1 {
        return Err("false stack result");
    }
    Ok(())
}

#[test]
fn replay_pr120_vectors() {
    let rows: Vec<Value> = serde_json::from_str(include_str!(
        "vectors/shrincsnet/p521_tapscript_vectors.json"
    ))
    .unwrap();
    assert_eq!(rows.len(), 49);
    let (mut positive, mut negative, mut inactive, mut p2mr) = (0, 0, 0, 0);
    for (i, row) in rows.iter().enumerate() {
        let active = row["flags"]
            .as_str()
            .unwrap()
            .split(',')
            .any(|f| f == "P521");
        if !active {
            inactive += 1;
        }
        let tx: Transaction = deserialize(&unhex(&row["tx"])).unwrap();
        let prev: Vec<TxOut> = row["prevouts"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| deserialize(&unhex(v)).unwrap())
            .collect();
        let input = row["index"].as_u64().unwrap() as usize;
        assert_eq!(prev.len(), tx.input.len());
        let expect = row.get("success").is_some();
        assert_ne!(expect, row.get("failure").is_some());
        let data = if expect {
            &row["success"]
        } else {
            &row["failure"]
        };
        assert_eq!(data["scriptSig"], "");
        let mut stack: Vec<_> = data["witness"]
            .as_array()
            .unwrap()
            .iter()
            .map(unhex)
            .collect();
        let budget = Witness::from_slice(&stack).size() + 50;
        let annex = if stack.last().unwrap().first() == Some(&0x50) {
            stack.pop()
        } else {
            None
        };
        let control = stack.pop().unwrap();
        let raw = stack.pop().unwrap();
        let script = Script::from_bytes(&raw);
        assert_eq!(control[0] & 0xfe, 0xc0);
        let program = prev[input].script_pubkey.as_bytes();
        match program {
            [0x51, 32, key @ ..] => {
                let output = XOnlyPublicKey::from_slice(key).unwrap();
                assert!(
                    ControlBlock::decode(&control)
                        .unwrap()
                        .verify_taproot_commitment(&Secp256k1::verification_only(), output, script)
                );
            }
            [0x52, 32, root @ ..] => {
                assert_eq!(control[0], 0xc1);
                assert_eq!(control.len() % 32, 1);
                assert!(control.len() <= 1 + 128 * 32);
                let mut node = TapNodeHash::from_script(script, LeafVersion::TapScript);
                for h in control[1..].as_chunks::<32>().0 {
                    node = TapNodeHash::from_node_hashes(node, TapNodeHash::from_slice(h).unwrap());
                }
                assert_eq!(node.as_byte_array(), root);
                p2mr += 1;
            }
            _ => panic!("unknown witness program"),
        }
        let ctx = Spend {
            tx: &tx,
            prev: &prev,
            input,
            script,
            annex: annex.as_deref(),
        };
        let result = run(&ctx, active, stack, budget);
        assert_eq!(
            result.is_ok(),
            expect,
            "case {i} {}: {result:?}",
            row["comment"]
        );
        if result.is_ok() {
            positive += 1;
        } else {
            negative += 1;
        }
    }
    assert_eq!((positive, negative, inactive, p2mr), (23, 26, 2, 5));
}
