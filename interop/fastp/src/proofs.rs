// These harnesses call the production Rust byte operations. Curve and SHAKE
// calls are outside their scope. Use the portable build with Kani.
use super::{compressed, transcript};

#[kani::proof]
fn packed66() {
    let input: [u8; 66] = kani::any();
    let mut output: [u8; 67] = kani::any();
    let ok = compressed(&input, &mut output);
    assert_eq!(ok, matches!(input[0], 0 | 1 | 128 | 129));
    if ok {
        assert_eq!(output[0], 2 + input[0] / 128);
        assert_eq!(output[1], input[0] % 128);
        assert_eq!(&output[2..], &input[1..]);
    }
}

#[kani::proof]
fn digit() {
    let byte: u8 = kani::any();
    let order: u8 = kani::any();
    let multiple: i32 = kani::any();
    let carry: i32 = kani::any();
    kani::assume((0..=127).contains(&multiple));
    kani::assume((-127..=0).contains(&carry));
    let (low, next) = transcript::subtract_digit(byte, order, multiple, carry);
    assert!((-127..=0).contains(&next));
    assert_eq!(
        256 * next + i32::from(low),
        i32::from(byte) - multiple * i32::from(order) + carry
    );
}

#[kani::proof]
#[kani::unwind(68)]
fn canonical() {
    let input: [u8; 66] = kani::any();
    let result = transcript::reduce(input);
    assert!(result < transcript::ORDER);
    if input < transcript::ORDER {
        assert_eq!(result, input);
    }
}

#[kani::proof]
fn public_origin() {
    let raw: [u8; 146] = kani::any();
    let root_ok = raw[7] != 0 || (raw[8..12] == [0; 4] && raw[12..16] == [0; 4]);
    let v4 = raw[..4] == *b"P521" && raw[4] == 4 && raw[5] == 1 && raw[6] == 1;
    assert_eq!(super::wallet::header(&raw), v4 && root_ok);
}

#[kani::proof]
fn public_child_index() {
    let parent: u8 = kani::any();
    let child: u8 = kani::any();
    let received: u32 = kani::any();
    let requested: u32 = kani::any();
    assert_eq!(
        super::wallet::follows(parent, child, received, requested),
        u16::from(child) == u16::from(parent) + 1
            && received == requested
            && received & 0x8000_0000 == 0,
    );
}

// Use an independent unsigned addition to undo the signed Rust loop.
// Covers the first pass and every valid input to the optional second pass.
#[kani::proof]
#[kani::unwind(68)]
fn subtract_whole() {
    let original: [u8; 66] = kani::any();
    let mut bytes = original;
    let q = if kani::any() {
        kani::assume(original >= transcript::ORDER);
        1
    } else {
        u16::from(original[0] / 2)
    };
    transcript::subtract(&mut bytes, i32::from(q));
    let mut carry = 0u16;
    for i in (0..66).rev() {
        let sum = u16::from(bytes[i]) + q * u16::from(transcript::ORDER[i]) + carry;
        assert_eq!(sum as u8, original[i]);
        carry = sum >> 8;
    }
    assert_eq!(carry, 0);
}

#[kani::proof]
fn public_child_envelope() {
    let depth: u8 = kani::any();
    let id: [u8; 32] = kani::any();
    let index: u32 = kani::any();
    let chain: [u8; 64] = kani::any();
    let point = fastp::Point::<66>(kani::any());
    kani::assume(point.0[0][0] <= 1);
    let raw = super::wallet::child_bytes(depth, &id, index, &chain, &point);
    assert_eq!(raw.is_some(), depth != 255 && index < 0x8000_0000);
    if let Some(bytes) = raw {
        assert!(super::wallet::header(&bytes));
        assert_eq!(bytes[7], depth + 1);
        assert_eq!(&bytes[8..12], &id[..4]);
        assert_eq!(u32::from_be_bytes(bytes[12..16].try_into().unwrap()), index);
        assert_eq!(&bytes[16..80], &chain);
        let mut sec = [0; 67];
        assert!(compressed(&bytes[80..], &mut sec));
        assert_eq!(sec[0], 2 + point.0[1][65] % 2);
        assert_eq!(&sec[1..], &point.0[0]);
    }
}

// Compare the actual streaming interface to a flat reference layout.
// The constants and offsets are independent of the framing loop.
fn trace<const N: usize, const LEN: usize>(tag: &[u8], parts: &[&[u8]]) -> [u8; LEN] {
    let mut bytes = [0; LEN];
    let mut used = 0;
    transcript::absorb::<N>(tag, parts, |part| {
        bytes[used..used + part.len()].copy_from_slice(part);
        used += part.len();
    });
    assert_eq!(used, LEN);
    assert_eq!(&bytes[..8], &10u64.to_be_bytes());
    assert_eq!(&bytes[8..18], b"libp521/v4");
    assert_eq!(&bytes[18..26], &8u64.to_be_bytes());
    assert_eq!(&bytes[26..34], b"SHAKE256");
    bytes
}

#[kani::proof]
#[kani::unwind(68)]
fn hd_transcripts() {
    let key: [u8; 66] = kani::any();
    let chain: [u8; 64] = kani::any();
    let index: u32 = kani::any();
    let id = trace::<32, 129>(b"hd/id", &[&key]);
    assert_eq!(&id[34..42], &5u64.to_be_bytes());
    assert_eq!(&id[42..47], b"hd/id");
    assert_eq!(&id[47..55], &32u64.to_be_bytes());
    assert_eq!(&id[55..63], &66u64.to_be_bytes());
    assert_eq!(&id[63..], &key);
    let hd = trace::<130, 217>(b"hd/normal", &[&chain, &key, &index.to_be_bytes()]);
    assert_eq!(&hd[34..42], &9u64.to_be_bytes());
    assert_eq!(&hd[42..51], b"hd/normal");
    assert_eq!(&hd[51..59], &130u64.to_be_bytes());
    assert_eq!(&hd[59..67], &64u64.to_be_bytes());
    assert_eq!(&hd[67..131], &chain);
    assert_eq!(&hd[131..139], &66u64.to_be_bytes());
    assert_eq!(&hd[139..205], &key);
    assert_eq!(&hd[205..213], &4u64.to_be_bytes());
    assert_eq!(&hd[213..], &index.to_be_bytes());
}

#[kani::proof]
#[kani::unwind(68)]
fn sighash_transcript() {
    let r: [u8; 66] = kani::any();
    let key: [u8; 66] = kani::any();
    let msg: [u8; 32] = kani::any();
    let data = trace::<66, 255>(b"schnorr/challenge", &[&r, &key, &msg]);
    assert_eq!(&data[34..42], &17u64.to_be_bytes());
    assert_eq!(&data[42..59], b"schnorr/challenge");
    assert_eq!(&data[59..67], &66u64.to_be_bytes());
    assert_eq!(&data[67..75], &66u64.to_be_bytes());
    assert_eq!(&data[75..141], &r);
    assert_eq!(&data[141..149], &66u64.to_be_bytes());
    assert_eq!(&data[149..215], &key);
    assert_eq!(&data[215..223], &32u64.to_be_bytes());
    assert_eq!(&data[223..], &msg);
}

#[kani::proof]
#[kani::unwind(68)]
fn private_reduce() {
    let raw: [u8; 66] = kani::any();
    let mut x = raw;
    // subtract_whole already covers the common first pass. Compare
    // final passes for every intermediate value, even those above 2n.
    transcript::finish_secret(&mut x, &mut kani::any());
    let mut expected = raw;
    if raw >= transcript::ORDER {
        transcript::subtract(&mut expected, 1);
    }
    assert_eq!(x, expected);
}

#[kani::proof]
#[kani::unwind(68)]
fn private_scalar() {
    let raw: [u8; 66] = kani::any();
    assert_eq!(
        transcript::valid_secret(&raw),
        raw != [0; 66] && raw < transcript::ORDER
    );
}

#[kani::proof]
fn private_origin() {
    let raw: [u8; 146] = kani::any();
    let root_ok = raw[7] != 0 || (raw[8..12] == [0; 4] && raw[12..16] == [0; 4]);
    let v4 = raw[..4] == *b"P521" && raw[4] == 4 && raw[5] == 1 && raw[6] == 0;
    assert_eq!(super::signing::header(&raw), v4 && root_ok);
}

#[kani::proof]
#[kani::unwind(68)]
fn private_nonce() {
    let aux: [u8; 32] = kani::any();
    let key: [u8; 66] = kani::any();
    let secret: [u8; 66] = kani::any();
    let mask: [u8; 66] = kani::any();
    let msg: [u8; 32] = kani::any();
    let data = trace::<66, 101>(b"schnorr/aux", &[&aux]);
    assert_eq!(&data[34..42], &11u64.to_be_bytes());
    assert_eq!(&data[42..53], b"schnorr/aux");
    assert_eq!(&data[53..61], &66u64.to_be_bytes());
    assert_eq!(&data[61..69], &32u64.to_be_bytes());
    assert_eq!(&data[69..], &aux);
    let mut masked = mask;
    transcript::mask(&mut masked, &secret);
    let data = trace::<66, 251>(b"schnorr/nonce", &[&masked, &key, &msg]);
    assert_eq!(&data[34..42], &13u64.to_be_bytes());
    assert_eq!(&data[42..55], b"schnorr/nonce");
    assert_eq!(&data[55..63], &66u64.to_be_bytes());
    assert_eq!(&data[63..71], &66u64.to_be_bytes());
    for i in 0..66 {
        assert_eq!(data[71 + i], mask[i] ^ secret[i]);
    }
    assert_eq!(&data[137..145], &66u64.to_be_bytes());
    assert_eq!(&data[145..211], &key);
    assert_eq!(&data[211..219], &32u64.to_be_bytes());
    assert_eq!(&data[219..], &msg);
}

#[kani::proof]
#[kani::unwind(68)]
fn private_hd() {
    let seed: [u8; 64] = kani::any();
    let chain: [u8; 64] = kani::any();
    let secret: [u8; 66] = kani::any();
    let index: u32 = kani::any();
    let data = trace::<130, 131>(b"hd/master", &[&seed]);
    assert_eq!(&data[34..42], &9u64.to_be_bytes());
    assert_eq!(&data[42..51], b"hd/master");
    assert_eq!(&data[51..59], &130u64.to_be_bytes());
    assert_eq!(&data[59..67], &64u64.to_be_bytes());
    assert_eq!(&data[67..], &seed);
    let data = trace::<130, 219>(b"hd/hardened", &[&chain, &secret, &index.to_be_bytes()]);
    assert_eq!(&data[34..42], &11u64.to_be_bytes());
    assert_eq!(&data[42..53], b"hd/hardened");
    assert_eq!(&data[53..61], &130u64.to_be_bytes());
    assert_eq!(&data[61..69], &64u64.to_be_bytes());
    assert_eq!(&data[69..133], &chain);
    assert_eq!(&data[133..141], &66u64.to_be_bytes());
    assert_eq!(&data[141..207], &secret);
    assert_eq!(&data[207..215], &4u64.to_be_bytes());
    assert_eq!(&data[215..], &index.to_be_bytes());
}
