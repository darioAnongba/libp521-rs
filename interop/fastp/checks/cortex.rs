// Bare-metal public inputs only. The emulator counts instructions between
// calls to mark. No operating system, allocator or device peripherals.
#![no_std]
#![no_main]

use core::hint::black_box;
use hashstone_fastp::{CURVE_WORDS, Cpu, EXTRA_WORDS, Item, P521, PublicNode, Work, verify};

include!(env!("PUBLIC_CASES"));

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    mark(0);
    loop {
        core::hint::spin_loop()
    }
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn mark(tag: u32) {
    black_box(tag);
}

#[unsafe(no_mangle)]
pub extern "C" fn check() -> ! {
    let mut work = Work::new();
    let mut storage = [0; CURVE_WORDS];
    let mut extra = [0; EXTRA_WORDS];
    let curve = P521::new(&mut storage, &mut work, Cpu::detect()).unwrap();
    let verifier = curve.extend(&mut extra, &mut work).unwrap();
    let item = black_box(CASES[0]);
    mark(1);
    let valid = verify(
        &verifier,
        &mut work,
        item.public,
        item.message,
        item.signature,
    );
    mark(2);
    assert!(valid && EXPECTED[0]);
    let parent = PublicNode::parse(&verifier, &mut work, NODES[1]).unwrap();
    mark(3);
    let child = parent
        .derive_child(&verifier, &mut work, black_box(42))
        .unwrap();
    mark(4);
    assert_eq!(&child, NODES[2]);
    assert!(!verify(
        &verifier,
        &mut work,
        item.public,
        b"changed",
        item.signature
    ));
    mark(5);
    panic!()
}
