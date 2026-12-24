//! Tests that follow the compiled code instruction by instruction, in a child under ptrace.
use super::*;

extern "C" {
    fn fork() -> i32;
    fn ptrace(request: i64, pid: i64, address: usize, data: usize) -> i64;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn kill(pid: i32, signal: i32) -> i32;
    fn raise(signal: i32) -> i32;
    fn _exit(status: i32) -> !;
}
const PC: usize = if cfg!(target_arch = "x86_64") { 16 } else { 32 }; // in struct user_regs_struct

/// Runs f in a child, and shows its registers and next four bytes of code before each step. If see changes the
/// registers, the child gets them. Returns the low 20 bits of the result.
fn follow(f: impl FnOnce() -> u32, mut see: impl FnMut(&mut [u64; 34], u32)) -> u32 {
    unsafe {
        let child = fork();
        if child == 0 {
            if ptrace(0, 0, 0, 0) != 0 {
                _exit(1) // TRACEME is refused, and waitpid would not report a stop
            }
            raise(19);
            let x = f();
            raise(34 + (x >> 16 & 15) as i32);
            raise(34 + (x >> 12 & 15) as i32);
            raise(34 + (x >> 8 & 15) as i32);
            _exit(x as i32 & 255)
        }
        let (mut status, mut high, mut steps) = (0, 0, 0);
        while waitpid(child, &mut status, 0) == child && status & 255 == 127 {
            let (mut r, signal) = ([0u64; 34], status >> 8 & 255);
            assert!(signal == 19 || signal == 5 || signal >= 34 || kill(child, 9) > 0, "signal {signal}"); // else kill, and fail
            high = if signal >= 34 { high << 4 | (signal - 34) } else { high };
            let mut vector = [r.as_mut_ptr() as usize, 272];
            ptrace(0x4204, child as i64, 1, vector.as_mut_ptr() as usize); // GETREGSET, PRSTATUS
            let was = r;
            see(&mut r, (was[PC] as *const u32).read_unaligned());
            if r != was {
                ptrace(0x4205, child as i64, 1, vector.as_mut_ptr() as usize);
            }
            ptrace(9, child as i64, 0, 0); // SINGLESTEP
            steps += 1;
        }
        assert!(steps > 9, "ptrace is refused");
        (high << 8 | status >> 8 & 255) as u32
    }
}

/// Returns the number of steps and a hash of their places.
#[cfg(not(debug_assertions))]
fn trace(f: impl FnOnce() -> bool) -> (u64, u64) {
    let mut t = (0, 0u64);
    follow(|| core::hint::black_box(f()) as u32 & 0, |r, _| t = (t.0 + 1, (t.1 ^ r[PC]).wrapping_mul(0x9e3779b97f4a7c15)));
    t
}

/// INVERT takes the same steps for all secrets, 0 among them, and stops early on a public 0.
#[cfg(not(debug_assertions))]
fn inversions<const L: usize>(mut c: Curve<L>) {
    c.c.field.passes = 5;
    let [zero, one, public] = [("0", false), ("123456789abcdef", false), ("0", true)].map(|(x, public)| {
        let w = &mut Work::new();
        w.p.open(c.c.field, false);
        w.p.invert(T0, T0, N, public);
        let op = [w.p.op[0], END];
        c.c.memory(&mut w.p).set_slot(T0, hex(x.as_bytes()));
        trace(|| c.c.field.run(&op, &mut w.p.m, &[], (&[], &[]), &mut []))
    });
    assert!(zero == one && public.0 < zero.0 / 2, "{zero:?} {one:?} {public:?}");
}

#[test]
#[cfg(not(debug_assertions))]
fn inversions_run_out() {
    each::<48>(inversions);
    each::<66>(inversions);
}

/// Calls on secrets begin with 64 stores of zero, and so many follow the digest, long before the end of sign.
#[test]
#[cfg(target_arch = "x86_64")]
fn drained() {
    let (w, d, seed) = (&mut Work::new(), Secret([1; 48]), Secret([7; 32]));
    let c = P384::new(vec![0; CURVE_WORDS].leak(), w, Cpu::detect()).unwrap();
    let q = c.public_key(w, &d).unwrap();
    let peer = c.prepare_peer(w, vec![0; PEER_WORDS], &q, &seed).unwrap();
    let (e, eight) = (c.extend(vec![0; public::EXTRA_WORDS].leak(), w).unwrap(), public::Secrets([[1; 48]; 8]));
    for call in 0..7 {
        let mut f = || match call {
            0 => c.public_key(w, &d).is_ok(),
            1 => c.sign(w, &d, &d, &[]).is_ok(),
            2 => c.ecdh(w, &mut Secret::zero(), &d, &Point([[0; 48]; 2]), &seed).is_err(),
            3 => c.ecdh_prepared(w, &mut Secret::zero(), &d, &peer).is_ok(),
            4 => e.multiply(w, &mut public::Secrets([[0; 48]; 2]), &d, &Point([[0; 48]; 2]), &seed).is_err(),
            5 => e.public_keys8(w, &mut [[[0; 48]; 2]; 8], &eight).is_ok(),
            _ => e.sign8(w, &mut [[[0; 48]; 2]; 8], &eight, &eight, &[]).is_ok(),
        };
        let (mut steps, mut run, mut drains) = (0, 0, Vec::new());
        let passed = follow(
            || f() as u32,
            |r, _| {
                let code = unsafe { (r[PC] as *const [u8; 9]).read() };
                run = if code == [0x48, 0xc7, 0x44, 0x24, 0xf8, 0, 0, 0, 0] { run + 1 } else { 0 }; // mov qword ptr [rsp − 8], 0
                steps += 1;
                drains.extend((run == 64).then_some(steps));
            },
        );
        let early = drains.iter().zip([400, steps / 10]).all(|(&end, bound)| end < bound);
        assert!(passed == 1 && early && drains.len() == 1 + (call % 5 == 1) as usize, "{call} {drains:?}");
    }
}

/// A barrier follows the write of DIT on every path: sb if the processor is said to have it, else dsb nsh and isb.
#[test]
#[cfg(target_arch = "aarch64")]
fn barriers() {
    const SYSTEM: [u32; 5] = [0xd503415f, 0xd50330ff, 0xd503379f, 0xd5033fdf, 0xd503201f]; // msr dit, sb, dsb, isb, nop
    for cpu in [0, Cpu::DIT, Cpu::SB, Cpu::DIT | Cpu::SB].map(|x| x & Cpu::detect().0) {
        let mut seen = Vec::new();
        let f = || {
            let was = crate::arch::enter(cpu as u64);
            unsafe { core::arch::asm!("nop") };
            crate::arch::leave(was)
        };
        follow(|| (f(), 0).1, |_, code| seen.extend(SYSTEM.iter().position(|&x| x == code)));
        let want = [&[0][..(cpu & Cpu::DIT != 0) as usize], if cpu & Cpu::SB != 0 { &[1] } else { &[2, 3] }, &[4]].concat();
        assert!(
            seen.windows(want.len()).any(|x| x == want) && seen.iter().filter(|&&x| x < 4).count() == want.len() - 1,
            "{seen:?}"
        );
    }
}

/// The assembly finds the bits of the processor: it sets DIT only if told to.
#[test]
#[cfg(target_arch = "aarch64")]
fn bits_reach_the_machine() {
    for cpu in [Cpu(Cpu::A64), Cpu::detect()] {
        let (c, w, mut set) = (Parameters::new(521, cpu, 0), &mut Work::new(), false);
        follow(
            || c.field.run(&[END | 1 << 8], c.memory(&mut w.p), &[], (&[], &[]), &mut []) as u32,
            |_, code| set |= code == 0xd503415f,
        );
        assert_eq!(set, cpu.0 & Cpu::DIT != 0);
    }
}

/// The assembly finds the bits of the processor: products take other steps if paced or wide.
#[test]
#[cfg(all(target_arch = "x86_64", feature = "asm", not(debug_assertions)))]
fn bits_reach_the_machine() {
    let [plain, paced, wide] = [0, Cpu::PACED, Cpu::WIDE].map(|more| {
        let (c, w, at) = (Parameters::new(521, Cpu::detect().only(Cpu::IFMA).prefer(more), 0), &mut Work::new(), FIELD_AT as u64);
        trace(|| c.field.run(&[MUL | 8 << 8 | at << 16 | at << 32 | at << 48, END], c.memory(&mut w.p), &[], (&[], &[]), &mut []))
    });
    assert!(Cpu::detect().0 & Cpu::IFMA == 0 || plain != paced && plain != wide && paced != wide);
}

/// detect on processors that are made up: the parent answers for getauxval.
#[test]
#[cfg(target_arch = "aarch64")]
fn detection() {
    extern "C" {
        fn getauxval(kind: u64) -> u64;
    }
    for hw in (0..64).flat_map(|i| [1u64 << i, !(1 << i)]) {
        let got = follow(crate::arch::detect, |r, _| {
            if r[PC] == getauxval as *const () as u64 {
                (r[0], r[PC]) = (
                    if r[0] == 16 {
                        hw
                    } else if r[0] == 26 {
                        hw.rotate_left(7)
                    } else {
                        0
                    },
                    r[30],
                );
            }
        });
        let has = |bit: u32, then: u32| if hw & 1 << bit != 0 { then } else { 0 };
        let routines = Cpu::TUNED | Cpu::LANES; // by the core, if HWCAP_CPUID
        assert_eq!(got & routines, has(11, Cpu::detect().0 & routines));
        assert_eq!(got & !routines, Cpu::A64 + has(24, Cpu::DIT + Cpu::PAIRS) + has(29, Cpu::SB) + has(22, has(58, Cpu::SVE2)));
        // HWCAP_DIT, HWCAP_SB, HWCAP_SVE with HWCAP2_SVE2 after the turn by 7
    }
}

/// The same for the kind of core: the parent answers for MIDR_EL1 and the length of vectors.
#[test]
#[cfg(target_arch = "aarch64")]
fn cores() {
    extern "C" {
        fn prctl(option: i32, ...) -> i32;
    }
    let detect = |midr: u64, bytes: u64| {
        follow(crate::arch::detect, |r, code| {
            if code & !31 == 0xd5380000 {
                (r[code as usize & 31], r[PC]) = (midr, r[PC] + 4);
            } else if r[PC] == prctl as *const () as u64 {
                assert_eq!(r[..5], [51, 0, 0, 0, 0]);
                (r[0], r[PC]) = (bytes, r[30]);
            }
        }) & (Cpu::TUNED | Cpu::LANES)
    };
    let both = Cpu::TUNED | Cpu::LANES;
    for (midr, want) in [(0x4100d400, both), (0x4100d4f0, both), (0x4100d8e0, Cpu::TUNED)] {
        for i in 0..32 {
            let counts = 0xff00fff0u64 >> i & 1 == 1; // not variant, architecture and revision
            assert_eq!(detect(midr ^ 1 << i, 16), if counts { 0 } else { want }, "{midr:x} {i}");
            assert_eq!(detect(midr, 16 ^ 1 << i), if i < 16 && midr == 0x4100d4f0 { 0 } else { want });
        }
    }
}

/// detect on processors that are made up: the parent answers for cpuid and xgetbv.
#[test]
#[cfg(target_arch = "x86_64")]
fn detection() {
    let [intel, amd] = [b"Genu", b"Auth"].map(|x| u32::from_le_bytes(*x) as u64);
    let detect = |[leaves, vendor, model, c1, b7, c7, xcr0]: [u64; 7]| {
        follow(crate::arch::detect, |r, code| {
            let (a, b, c, d) = (10, 5, 11, 12);
            if code & 0xffff == 0xa20f {
                let leaf = [r[a] as u32, r[c] as u32];
                [r[a], r[b], r[c], r[d]] = match leaf {
                    [0, _] => [leaves, vendor, 0, 0],
                    [1, _] => [model, 0, c1, 0],
                    [7, 0] if leaves >= 7 => [0, b7, c7, 0],
                    _ => panic!("leaf {leaf:?}"),
                };
                r[PC] += 2;
            } else if code & 0xffffff == 0xd0010f {
                assert!(r[c] as u32 == 0 && c1 >> 27 & 1 == 1);
                (r[a], r[d], r[PC]) = (xcr0, 0, r[PC] + 3);
            }
        })
    };
    let ifma = Cpu::IFMA + Cpu::TUNED + Cpu::SPACED; // on Intel's cores
    let (all, ones) = (Cpu::MULX + ifma + Cpu::AVX512, u32::MAX as u64);
    for i in 0..32 {
        let (less, without) = (ones - (1 << i), |bits: &[u32], lost: u32| if bits.contains(&i) { lost } else { 0 });
        let [mulx, avx512] = [Cpu::MULX + ifma, Cpu::AVX512 + ifma];
        assert_eq!(detect([7, intel, 0, less, ones, ones, ones]), all - without(&[27, 28], all) - without(&[12], Cpu::TUNED)); // OSXSAVE, AVX; FMA
        let lost = without(&[3, 5, 8, 19], mulx) + without(&[16], avx512) + without(&[17, 21, 30, 31], ifma);
        assert_eq!(detect([7, intel, 0, ones, less, ones, ones]), all - lost);
        assert_eq!(detect([7, intel, 0, ones, ones, less, ones]), all - without(&[6], ifma)); // VBMI2
        assert_eq!(detect([7, intel, 0, ones, ones, ones, less]), all - without(&[1, 2], all) - without(&[5, 6, 7], avx512));
    }
    assert_eq!(detect([6, amd, 0, ones, ones, ones, ones]), 0);
    for (vendor, model, more) in [
        (amd, 0xa10f11, Cpu::AVX2),             // Zen 4
        (amd, 0xb00f21, Cpu::AVX2 + Cpu::WIDE), // Zen 5
        (intel, 0xb00f21, 0),
        (intel, 0x806f8, Cpu::PACED), // Sapphire Rapids
        (intel, 0xc06f2, Cpu::MIXED), // Emerald Rapids
        (intel, 0xa06d1, Cpu::SHORT), // Granite Rapids
    ] {
        assert_eq!(detect([13, vendor, model, ones, ones, ones, ones]), all + more - (vendor == amd) as u32 * Cpu::SPACED);
    }
    assert_eq!(detect([13, intel, 0x606a6, ones, ones, ones, ones]), all - Cpu::SPACED); // Ice Lake
    let (zen, fma) = (Cpu::AVX2 + Cpu::TUNED, 1 << 12);
    for (vendor, model, c1, more) in [
        (amd, 0x800f12, ones, Cpu::AVX2),                    // Zen
        (amd, 0x820f01, ones, Cpu::AVX2),                    // the last model of Zen
        (amd, 0x830f10, ones, zen + Cpu::PAIRS),             // Zen 2
        (amd, 0x830f10, ones - fma, Cpu::AVX2 + Cpu::PAIRS), // behind a hypervisor that hides FMA
        (amd, 0x830f10, fma + (3 << 27), zen + Cpu::PAIRS),  // with no other bits
        (amd, 0x8a0f00, ones, zen + Cpu::PAIRS),             // the last model of Zen 2
        (amd, 0x900f01, ones, zen),                          // the next family
        (amd, 0xa00f11, ones, zen),                          // Zen 3
        (intel, 0x830f10, ones, 0),
        (intel, 0x50657, ones, Cpu::TUNED), // Cascade Lake
        (intel, 0x50657, ones - fma, 0),
        (intel, 0x50647, ones, 0),
        (intel, 0x50667, ones, 0),
    ] {
        assert_eq!(detect([13, vendor, model, c1, ones - (1 << 16), ones, ones]), Cpu::MULX + more, "{model:x}");
    }
}
