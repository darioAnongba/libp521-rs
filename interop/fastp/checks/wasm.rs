// A linked consumer with no allocator, OS, entropy source or imported functions.
#![no_std]
#![no_main]

use hashstone_fastp::{
    CURVE_WORDS, Cpu, EXTRA_WORDS, Item, P521, PublicNode, Work, verify, verify_many,
};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

// Arrays of synthetic bytes and expected verdicts from the two reference fixtures.
include!(env!("PUBLIC_CASES"));

mod fixture;
mod protocols;

#[unsafe(no_mangle)]
pub extern "C" fn check() -> u32 {
    let mut work = Work::new();
    let mut storage = [0; CURVE_WORDS];
    let mut extra = [0; EXTRA_WORDS];
    let curve = P521::new(&mut storage, &mut work, Cpu::detect()).unwrap();
    let verifier = curve.extend(&mut extra, &mut work).unwrap();
    let mut results = [false; CASES.len()];
    assert!(!verify_many(&verifier, &mut work, &CASES, &mut results));
    assert!(results == EXPECTED);
    for (item, pass) in CASES.iter().zip(results) {
        assert_eq!(
            verify(
                &verifier,
                &mut work,
                item.public,
                item.message,
                item.signature
            ),
            pass
        );
    }
    let nodes = NODES.map(|raw| PublicNode::parse(&verifier, &mut work, raw).unwrap());
    assert!(!nodes[0].verify_child(&verifier, &mut work, 0x8000_0007, &nodes[1]));
    assert!(nodes[1].verify_child(&verifier, &mut work, 42, &nodes[2]));
    assert!(nodes[2].verify_child(&verifier, &mut work, 17, &nodes[3]));
    assert!(!nodes[2].verify_child(&verifier, &mut work, 42, &nodes[3]));
    assert_eq!(
        nodes[1].derive_child(&verifier, &mut work, 42).as_ref(),
        Some(NODES[2])
    );
    assert_eq!(
        nodes[2].derive_child(&verifier, &mut work, 17).as_ref(),
        Some(NODES[3])
    );
    for ((d, aux), item) in SIGNERS.iter().copied().zip(CASES) {
        let key = hashstone_fastp::SigningKey::from_bytes(d).unwrap();
        let sig = key.sign(&verifier, &mut work, item.message, aux).unwrap();
        assert!(sig == item.signature);
    }
    let seed: [u8; 64] = core::array::from_fn(|i| i as u8);
    let mut node = hashstone_fastp::PrivateNode::master(&seed).unwrap();
    for (index, expected) in [0x8000_0007, 42, 17].into_iter().zip(&NODES[1..]) {
        node = node.child(&verifier, &mut work, index).unwrap();
        assert!(node.to_public(&verifier, &mut work).as_ref() == Some(*expected));
    }
    protocols::run(&verifier, &mut work, |_| {});
    CASES.len() as u32
}
