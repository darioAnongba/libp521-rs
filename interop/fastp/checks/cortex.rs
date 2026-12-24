// Bare-metal synthetic inputs only. The emulator counts instructions between
// calls to mark. No operating system, allocator or device peripherals.
#![no_std]
#![no_main]

use core::hint::black_box;
use hashstone_fastp::{CURVE_WORDS, Cpu, EXTRA_WORDS, Item, P521, PublicNode, Work, verify};

include!(env!("PUBLIC_CASES"));

mod fixture;
mod protocols;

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
    let (d, aux) = black_box(SIGNERS[0]);
    let key = hashstone_fastp::SigningKey::from_bytes(d).unwrap();
    mark(5);
    let sig = key.sign(&verifier, &mut work, item.message, aux).unwrap();
    mark(6);
    assert!(sig == item.signature);
    let seed: [u8; 64] = core::array::from_fn(|i| i as u8);
    let master = hashstone_fastp::PrivateNode::master(&seed).unwrap();
    mark(7);
    let private = master
        .child(&verifier, &mut work, black_box(0x8000_0007))
        .unwrap();
    mark(8);
    let child = private.child(&verifier, &mut work, black_box(42)).unwrap();
    mark(9);
    assert!(child.to_public(&verifier, &mut work).as_ref() == Some(NODES[2]));
    mark(10);
    protocols::run(&verifier, &mut work, |tag| mark(tag));
    panic!()
}
