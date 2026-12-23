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

// Arrays of public bytes and expected verdicts from the two reference fixtures.
include!(env!("PUBLIC_CASES"));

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
    CASES.len() as u32
}
