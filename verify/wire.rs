// Import the actual dependency-free byte routines. Algebra and curve
// membership checks are outside this harness.
#[path = "../src/wire.rs"]
mod wire;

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
