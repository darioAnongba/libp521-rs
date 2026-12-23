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
