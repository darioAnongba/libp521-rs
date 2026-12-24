//! Draws the inputs for cases.rs and writes what the compiled code gives (make check-cosim).
extern crate std;
use super::*;
use std::{format, panic::*, string::*, vec, vec::Vec};

struct Draw(u64);
impl Draw {
    fn any(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 ^ self.0 >> 29).wrapping_mul(0x9e3779b97f4a7c15).rotate_left(32)
    }
    fn below(&mut self, n: usize) -> u64 {
        self.any() % n as u64
    }
    /// Words near 0, near a power of two, all ones, or any.
    fn edgy(&mut self, n: usize) -> Vec<u64> {
        let kind = self.below(4);
        let mut one = || {
            let (k, small) = (self.below(64), self.below(5).wrapping_sub(2));
            [0, !0, small, (1u64 << k).wrapping_add(small), !0 << k, self.any()]
                [if kind == 0 { 5 } else { self.below(6) as usize }]
        };
        (0..n).map(|_| one()).collect()
    }
    /// Nine words below m, or m less a little, or any.
    fn residue(&mut self, m: &[u64]) -> Vec<u64> {
        let (m, mut x) = (number(m, 0), number(&self.edgy(9), 0));
        let top = (0..9).rev().find(|&i| m[i] != 0).unwrap();
        if self.below(8) > 0 {
            x[top] &= !0 >> m[top].leading_zeros();
            x[top + 1..].fill(0);
            x = reduce(&x, &m);
        }
        [x, x, x, sub(&m, &[self.below(3), 0, 0, 0, 0, 0, 0, 0, 0]).0][self.below(4) as usize].to_vec()
    }
    /// Limbs of a weight up to 8, where 7 is allowed.
    fn limbs(&mut self) -> Vec<u64> {
        let weight = 1 + self.below(8);
        let most = |i: usize| (weight * ((1 << 58) + (1 << 14))) >> (i / 8);
        (0..9).map(|i| [0, most(i), most(i) - 1, self.any() % most(i)][self.below(4) as usize]).collect()
    }
    /// Big-endian bytes of a residue, eight to a word as cases.rs reads them.
    fn scalar(&mut self, m: &[u64], size: usize) -> Vec<u64> {
        let (x, mut w) = (self.residue(m), vec![0; 9]);
        (0..size).for_each(|i| w[i / 8] |= (x[(size - 1 - i) / 8] >> ((size - 1 - i) % 8 * 8) & 255) << (i % 8 * 8));
        w
    }
    fn instruction(&mut self, wide: usize) -> Vec<u64> {
        let (code, unit, size) = (1 + self.below(22), [6, 9][wide], [48, 66][wide]);
        // Slot, modulus, element, n, input, bytes, output, words, limbs and passes of INVERT, count, teeth, digit.
        let mut pick = |kind: u8| match kind {
            b's' => 10 * (8 + self.below(12)),
            b'm' => 0, // input puts the modulus in the first four slots
            b'e' => FIELD_AT as u64 + unit * self.below(30),
            b'n' => self.below(4),
            b'i' => self.below(2),
            b'b' => [size, size, 0, 1, 8, 9, 72, 73][self.below(8) as usize],
            b'o' => size * self.below(2),
            b'w' => unit,
            b'v' => [7, 9][wide] | self.below(2) << 4,
            b'p' => 10 * (8 + self.below(12)) | self.below(4) << 11,
            b'c' => 1 + self.below(9),
            b't' => self.below(3) | (3 + self.below(4)) << 8,
            b'd' => self.below(40),
            _ => 0,
        };
        let form = [
            "", "00sm", "bsi0", "bos0", "0sss", "0ssm", "wssm", "vpsm", "cdst", "0es0", "0se0", "neee", "neee", "neee", "neee",
            "neee", "nee0", "neew", "need", "c000", "0000", "ne00", "0000",
        ][code as usize];
        let f: Vec<u64> = form.bytes().map(&mut pick).collect();
        let word = code | f[0] << 8 | f[1] << 16 | f[2] << 32 | f[3] << 48;
        if code == SCAN {
            vec![word, self.below(3) | (4 << self.below(2)) << 32]
        } else {
            vec![word]
        }
    }

    /// Returns the inputs of case k, and the size of its output.
    fn input(&mut self, k: u64, i: usize) -> (Vec<u64>, usize) {
        let wide = i % 2;
        let mut slots = [0; 40];
        modulus(i as u64 % 4, &mut slots);
        match k {
            0 => (self.edgy(3), 8),
            1 => ([self.edgy(18), vec![self.any(), self.any()]].concat(), 49),
            2 => ([vec![i as u64], self.edgy(10)].concat(), 30),
            3 => (vec![i as u64], 40),
            4 => {
                let m = if i % 16 == 15 { self.edgy(40) } else { slots.to_vec() };
                ([vec![wide as u64], m, self.residue(&slots), self.residue(&slots), vec![self.any()]].concat(), 18)
            }
            5 => {
                ([vec![i as u64], self.residue(&PARAMETERS[0][0]), self.residue(&PARAMETERS[0][0]), vec![self.any()]].concat(), 9)
            }
            6 => ([vec![i as u64], self.limbs(), self.limbs(), vec![self.any()]].concat(), 9),
            7 => (self.edgy(10), 34),
            8 => {
                let (columns, lo) = ([4, 6, 8, 64, 87, 1, 5][self.below(7) as usize], self.below(4));
                ([vec![self.below(190), columns, lo, lo + self.below(9), self.any()], self.edgy(10)].concat(), 65)
            }
            9 => {
                let size = 8 << self.below(2);
                let head = vec![
                    i as u64 % 13,
                    self.below(5),
                    !0 >> [0, 6, 8][self.below(3) as usize],
                    self.below(20),
                    20 + self.below(580),
                    size,
                ];
                ([head, vec![self.below(size as usize - 3), self.below(200)], self.edgy(64)].concat(), 400)
            }
            10 => {
                modulus(wide as u64 + 2 * self.below(2), &mut slots);
                let mut p: Vec<u64> = (0..1 + self.below(6)).flat_map(|_| self.instruction(wide)).collect();
                p.extend([NEXT, END | self.below(2) << 8]);
                let head = vec![p.len() as u64, wide as u64, !0 >> [7, 7, 8, 0][self.below(4) as usize], 0, 0, 0, 0, 0];
                p.resize(40, 0);
                let tables = (0..160).map(|_| self.any() >> 7).collect();
                ([head, self.edgy(72), p, slots.to_vec(), tables].concat(), 21)
            }
            11 => (vec![i as u64, self.any()], 280),
            12 => (vec![i as u64, self.below(8192), self.any(), self.any()], 10),
            13 => (vec![i as u64], 2600),
            16 => {
                let most = [3, 5, 7, 12, 70, 130][self.below(6) as usize];
                ([vec![i as u64 % 27], self.edgy(3), vec![self.below(most), self.below(most)], self.edgy(5)].concat(), 10)
            }
            14 => (self.round::<48>(i), 60),
            _ => (self.round::<66>(i), 60),
        }
    }

    /// All is valid; or a point, a signature, d or k is not; or the sum in verify doubles, vanishes or lacks a term.
    fn round<const L: usize>(&mut self, i: usize) -> Vec<u64> {
        let (n, w, words) = (PARAMETERS[L / 66][1], &mut Work::new(), |b: &[u8], n| {
            (0..n).map(|i| word(&b.iter().skip(8 * i).take(8).rev().copied().collect::<Vec<_>>())).collect::<Vec<_>>()
        });
        let mut storage = vec![0; CURVE_WORDS];
        let c = Curve::<L>::new(&mut storage, w, Cpu(0)).unwrap();
        let mut valid = || self.scalar(&n, L).iter().map(|x| x >> 8 << 8 | 1 << 24).collect::<Vec<_>>();
        let (mut d, mut k, mut one) = (valid(), valid(), [0; L]);
        one[L - 1] = 1;
        let r = c.sign(w, &Secret(one), &Secret(bytes(&k, 0)), &[]).unwrap().0[0];
        let digest = |e: Words| {
            (0..L)
                .rev()
                .map(|j| 8 * j + 8 - 8 * L % 521 % 384)
                .map(|j| ((e[j / 64] as u128) << 64 | if j < 64 { 0 } else { e[j / 64 - 1] } as u128) >> (56 + j % 64))
                .map(|x| x as u8)
                .collect::<Vec<_>>()
        };
        let (mut h, mut size, mut flips) = (self.edgy(10), [64, 80, 48, 66, 32, 65][self.below(6) as usize], vec![0; 36]);
        match i % 10 {
            1 => flips[9] = 1 << 16,
            2 => flips[27] = 1 << 16,
            3 => d = vec![0; 9],
            4 => (d, h, size) = (words(&one, 9), words(&digest(from_bytes(&r)), 10), L as u64),
            5 => {
                (d, h, size) = (words(&one, 9), words(&digest(sub(&n, &from_bytes(&r)).0), 10), L as u64);
                flips = [vec![0; 18], words(&r, 9), words(&one, 9)].concat()
            }
            6 => size = 0,
            7 => (d, flips) = (vec![0; 9], vec![!0; 36]),
            8 => flips[18..27].copy_from_slice(&words(&r, 9)),
            9 => k = vec![!0; 9],
            _ => {}
        }
        [vec![[TWICE, NEXT][(i % 10 == 6) as usize]], d, k, self.edgy(4), h, vec![size], flips].concat()
    }
}

#[test]
fn cosim() {
    let number = |name: &str, or| std::env::var(name).map_or(or, |x| x.parse().unwrap());
    let (mut draw, times) = (Draw(number("FASTP_SEED", 1)), number("FASTP_ROUNDS", 1) as usize);
    let counts = [2000, 1000, 486, 4, 200, 4000, 4000, 300, 400, 300, 1000, 8, 2048, 13, 10, 10, 27000];
    let file = std::env::var("FASTP_COSIM").expect("make check-cosim");
    set_hook(std::boxed::Box::new(|_| {})); // many cases panic
    let all = move || {
        let (mut text, line) = (String::new(), |x: &[u64]| x.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
        for (k, i) in (0..17).flat_map(|k| (0..counts[k] * times).map(move |i| (k as u64, i))) {
            let (x, n) = draw.input(k, i);
            let mut out = vec![0; n];
            let got = catch_unwind(AssertUnwindSafe(|| case(k, &x, &mut out)));
            text += &format!("{k} {n} {} = {}\n", line(&x), got.map_or("panic".into(), |_| line(&out)));
        }
        std::fs::write(format!("{file}.offered"), crate::arch::ASSEMBLY.to_string()).and(std::fs::write(file, text)).unwrap()
    };
    std::thread::Builder::new().stack_size(1 << 26).spawn(all).unwrap().join().unwrap()
}

/// A few calls of each kind, for Miri. FASTP_CASES=14 or 15 makes a curve and calls all operations, in half an hour.
#[test]
fn few() {
    let cases: Vec<u64> = std::env::var("FASTP_CASES").map_or((0..14).chain([16]).collect(), |x| vec![x.parse().unwrap()]);
    let all = move || {
        let count = |k| match k {
            5..11 => 13,
            14 | 15 => 1,
            16 => 270,
            _ => 2,
        };
        for (k, i) in cases.iter().flat_map(|&k| (0..count(k)).map(move |i| (k, i))) {
            let (x, n) = Draw(k + 99 * i).input(k, i as usize);
            assert!(catch_unwind(|| case(k, &x, &mut vec![0; n])).is_ok() || k < 11 || k == 16);
        }
    };
    std::thread::Builder::new().stack_size(1 << 26).spawn(all).unwrap().join().unwrap()
}
