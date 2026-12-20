// Import the actual dependency-free byte routines. Algebra and curve
// membership checks are outside this harness.
#[path = "../src/wire.rs"]
mod wire;
use std::convert::TryInto;

#[kani::proof]
fn packed_sec_roundtrip() {
    let input: [u8; 66] = kani::any();
    let sec = wire::compressed(&input);
    assert_eq!(sec.is_some(), matches!(input[0], 0 | 1 | 128 | 129));
    if let Some(sec) = sec {
        assert_eq!(sec[0], 2 + input[0] / 128);
        assert_eq!(wire::packed(&sec), Some(input));
    }
}

#[kani::proof]
fn sec_packed_roundtrip() {
    let input: [u8; 67] = kani::any();
    let packed = wire::packed(&input);
    assert_eq!(
        packed.is_some(),
        (input[0] == 2 || input[0] == 3) && input[1] < 2
    );
    if let Some(packed) = packed {
        assert_eq!(wire::compressed(&packed), Some(input));
    }
}

#[kani::proof]
fn header_acceptance_and_roundtrip() {
    let bytes: [u8; 16] = kani::any();
    let public: bool = kani::any();
    let version: u8 = kani::any();
    let origin = wire::Origin::decode(&bytes, public, version);
    let valid = bytes[..6] == [80, 53, 50, 49, version, 1]
        && bytes[6] == if public { 1 } else { 0 }
        && (bytes[7] != 0 || bytes[8..] == [0; 8]);
    assert_eq!(origin.is_some(), valid);
    if let Some(origin) = origin {
        assert_eq!(origin.encode(public, version), bytes);
        let other: u8 = kani::any();
        if other != version {
            assert!(wire::Origin::decode(&bytes, public, other).is_none());
        }
        assert!(wire::Origin::decode(&bytes, !public, version).is_none());
    }
}

#[kani::proof]
fn depth_never_wraps() {
    let depth: u8 = kani::any();
    let origin = wire::Origin {
        depth,
        ..Default::default()
    };
    let index: u32 = kani::any();
    let parent: [u8; 4] = kani::any();
    let public: bool = kani::any();
    let version: u8 = kani::any();
    let next = origin.next(parent, index);
    assert_eq!(next.is_none(), depth == 255);
    if let Some(node) = next {
        assert_eq!(node.depth, depth + 1);
        assert_eq!(node.index, index);
        assert_eq!(node.parent, parent);
        assert_eq!(
            wire::Origin::decode(&node.encode(public, version), public, version),
            Some(node)
        );
    }
}

#[kani::proof]
fn compact_preserves_full_signature() {
    let sig: [u8; 132] = kani::any();
    // Only called with already validated components.
    kani::assume(matches!(sig[0], 0 | 1 | 128 | 129) && sig[66] < 2);
    let short = wire::pack(&sig);
    assert_eq!(short[0], sig[0] + 2 * sig[66]);
    assert_eq!(wire::restore(&short), Some(sig));
}

#[kani::proof]
fn compact_has_one_encoding() {
    let raw: [u8; 131] = kani::any();
    let restored = wire::restore(&raw);
    assert_eq!(restored.is_some(), raw[0] % 128 < 4);
    if let Some(sig) = restored {
        assert_eq!(wire::pack(&sig), raw);
    }
}

// Both payloads are arbitrary. Key validity is checked separately in Node.
#[kani::proof]
fn envelope_decode_is_exact() {
    let bytes: [u8; 146] = kani::any();
    let public = kani::any();
    let version = kani::any();
    let fields = wire::Envelope::decode(&bytes, public, version);
    let header = wire::Origin::decode(bytes[..16].try_into().unwrap(), public, version);
    assert_eq!(fields.as_ref().map(|f| f.origin), header);
    if let Some(fields) = fields {
        assert_eq!(fields.chain, &bytes[16..80]);
        assert_eq!(fields.key, &bytes[80..]);
        let mut written = [0; 146];
        fields.write(&mut written, public, version);
        assert_eq!(written, bytes);
        kani::cover!(public);
        kani::cover!(!public);
    }
}

// Overwriting an existing buffer must replace every byte, including both
// ends of the chain/key boundary. Metadata and key kind are independent
// of the payload, even for an arbitrary non-root parent fingerprint.
#[kani::proof]
fn envelope_write_is_exact() {
    let origin = wire::Origin {
        depth: kani::any(),
        parent: kani::any(),
        index: kani::any(),
    };
    kani::assume(origin.depth != 0 || (origin.parent == [0; 4] && origin.index == 0));
    let public = kani::any();
    let version = kani::any();
    let chain: [u8; 64] = kani::any();
    let key: [u8; 66] = kani::any();
    let mut raw: [u8; 146] = kani::any();
    wire::Envelope {
        origin,
        chain: &chain,
        key: &key,
    }
    .write(&mut raw, public, version);
    assert_eq!(raw[..16], origin.encode(public, version));
    let view = wire::Envelope::decode(&raw, public, version).unwrap();
    assert_eq!(view.origin, origin);
    assert_eq!(*view.chain, chain);
    assert_eq!(*view.key, key);
    assert!(wire::Envelope::decode(&raw, !public, version).is_none());
    kani::cover!(origin.depth == 0);
    kani::cover!(origin.depth == u8::MAX);
}
