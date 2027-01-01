//! Further calls, for protocols that give the verifier more than ECDSA does (chapter 8). But for multiply and the calls on
//! eight, all data here is public. c/public.h has the arguments.
//!
//! A comb's teeth need not be multiples of one point. With other points for teeth an addition can fail; then F is zero,
//! as in verify, the result counts as inconclusive, and a complete path decides. If F is not zero, the sum is right.
use super::*;

numbers!(usize, 0; MULTIPLY BASES HALVES HALVES_SUM EQUAL EIGHT_KEYS EIGHT_SIGNATURES RANGE WEIGH OPEN HEADS TABLES);
numbers!(usize, TABLES + 3; SIGNS PIECES ROW JOIN CLOSE LIFT);
const SHARES: usize = LIFT + 4;
const EXTRA: usize = SHARES + 11;
/// Returns the program of the first of count points.
fn first_share(count: usize) -> usize {
    SHARES + count - 1 - (count == 2) as usize
}
/// For the comb of a point seen once.
fn columns_once(field: &Field) -> usize {
    field.bits.div_ceil(6)
}
const STASH: Run = run(72, 32); // above the elements of ON_CURVE and the runs of once_from
/// Calls on eight keep X, N, F² and F³ of their sums here, then eight digests and eight further numbers below n.
const PARKED: Run = run(CAPACITY - 64, 48);
const LIFTED: [usize; 4] = [1, 4, 8, 16]; // points that the programs from LIFT on complete
const SHARED: [usize; 11] = [2, 2, 3, 3, 3, 6, 6, 6, 6, 6, 6]; // points among which the programs from SHARES on divide the teeth
const GROUP: usize = 83;
const ENTRIES: usize = 64;
const RUN: usize = 8;
const BANDS_AT: usize = 32;
const WEIGHT_BANDS: usize = 2;
numbers!(usize, 0; SUM_X SUM_Y NEXT_X); // the y behind NEXT_X
numbers!(usize, 4; CHAIN HEADS_AT);
const OFF: Run = run(12, 1); // zero if all teeth are on the curve
const MET: Run = run(13, 1); // zero if an addition has met equal x
const PIECE_BYTES: usize = 6; // a band has two pieces of columns, since seven teeth of a piece have to fit a number
const APART: usize = 72; // bytes from one number of a claim or of the teeth to the next
const BY: usize = WORK;
const WEIGHT: usize = WORK + 1;
/// Spare teeth: \[2^(41v)\]G for v from 1 to 7.
const SPARE: [[Words; 14]; 2] = [
    [
        hex(b"6f44b85f8cea70bd24d1f005553a465c0b3ccf02d47a1044b6ad34d66ac75da695a624cd1072534d0f5dcfcc46fb3d63"),
        hex(b"98aa85b54c254ec3abe969010ac087d625cea93dd3971d8ec19b2b31d382eccc2ef7fe8715b257759ed48d41969ed02c"),
        hex(b"470df2a08d564334f48cc136892db5a3a5224bc9f1ae0df729c526cd0b05c74b4d95d9c0ccbab7337a99761f3a9d8caf"),
        hex(b"e36389ce96fcbb8d4655716c9942d777c7790f33271bf94454723439d6ba3734656b622f82c88f214f1f6a9e6c143072"),
        hex(b"a068909f7c3f582957cc340b8b5cf0604cef534f395542c19212c4aee9ce4617e739b7afc66ddad317ef0288c00ea431"),
        hex(b"bea3c1351abdfcef6f1bdec1e56f1fd6015d6d9b9f9bf24f9a10b64658d2ea8f0c412e87331ef7616fbfaedd5cbf427a"),
        hex(b"137d087286fea1b0356556fe9d07fdddb56aa4a4f2ddd3e9a02d41138172145c59bbaa8709dd1ca27aa293664ec91657"),
        hex(b"9586a28c7820e29e732f05a054041a11b603544f6e41c6861283110d41df85f80db3df0ec2472c1542e9a2862f711ecf"),
        hex(b"522aa0f6a47ab3cd3fb65042eccea1db1632adfa550d64219055df0f99eef87dbc7dc221f5e4f836939adac418ae2aa1"),
        hex(b"61b26784b039dac956b4d70c88c2f85b466c77a3ffc3ac60e320ede66498df674078d9f414ef8a1b44fa6cbce073d866"),
        hex(b"b3c3ae918c5dd74237a84668871050ff30ae97483e05d22d7c888fac0f4d33601189e71c092a356642e9d4e4dc0bd11c"),
        hex(b"70447208859990b481ff2a308886ee6d690bcac2f95c081f65f5caa865610c6ac00ebd7c744cc26ee31c626a7097a773"),
        hex(b"fdb21f05c0fc08d9d28d47e53592506b6c697751fe1edbbe98e4bdeb8b61b0f060aa7b7d9f82d61a1855da7c6f9e9275"),
        hex(b"b91c9e3249ddf46a8fd4d490f22d40d52dad6c1795686842d01ae8cc7df51ad44882cd220d9995c856c11bbce5713d3e"),
    ],
    [
        hex(b"02d4afedcffd395d1d1384543c64c388edb697d5cef82322b00142644cc66f3bbe\
              03d44ea3eb32b2e16436d0d6a696e3e7efae0515c63176a50a6149ac821a91383"),
        hex(b"185a5969ec77e8fae93de73e95b6af2e2693e6f6876de680d87b1f54568f00346b\
              e8dca1315d98790d2c7c5f3d3dfc8263d003daaa65d827e5ca7b35fac84cec5f9"),
        hex(b"1133b94b3ebf41158f16147d39bfe11c289860263daeead8f82af97df129ed107a\
              2f34cdc49b9513257576c89c847e189340bb42c882f02748ec9d22d532c51ab39"),
        hex(b"16af5d4e58ee9b3c11d863fc87abb498d81f0c76bb60eac5025567a1293f695397\
              933dd5df87893855db4a79290daf5817f9a54f1a2f71f1726c4c84d7cf747d887"),
        hex(b"01bf21b5d1d2a79f133433dd2d7c57c66fb1d202d44a6b461ae18d4fc46a291bff\
              e1b97c831168af442a930bd6a8c208b86b542445a99bb8ab7a549238eb310bea8"),
        hex(b"1706181d1c0c3f593726cbbd15fb9c12355f4d713a358e5f39859ccfea158910f9\
              af8111ac33af62c904e1b01fa9711ab88904b8dcd7eff1bd499343aa32ee37543"),
        hex(b"0b3bcff66acd4a20677417619c6173c7f4f001c2c965b608fa35bf7b3a78429894\
              7aa71c57f06aa6c21213f80e023f375fe32f47dd21bc66a3f7b9409bb42df612f"),
        hex(b"12c954bc056a10dc7881e1af5cbda76d272265226c5ff10fa6de40163d89e4c1eb\
              37eace6f96b0dac71f6a508fddfd32c0d8f39155ef875e59181b9b5640603bc79"),
        hex(b"0daa82fd7fbd31a6f2fa131ea2135ae7bebc2fd66e44db635786300a32fc5d6363\
              d6be70c098cecec62b469884dd7e7b5d55568005c7ba3a1a6e3169760d3a4d912"),
        hex(b"00b3c220ab3a81354f606d1a845b3059f588e9436e30d958521139e88760ffc8eb\
              05733cc11a70dd871c87881678934a09b72865157a4ea0abe1280d69100deb4b3"),
        hex(b"056e2d943f5c7ca562dcdf7237b0200ddb12214296a41a8ec10f6e99141ad41ce7\
              0cd83121b93217c7f07228775f6753eec7cdf9c24e192a20d21e292cb67355505"),
        hex(b"15dd5a98fdcd51b962f1c54fe695ba3f7a9ea9c160b84162e6bb131c000970be1e\
              59cbc405a6136b3f73c9e84d12a07248a33ff2e7e31099d8a9f743d7c9627a12e"),
        hex(b"10532d4dfa067275e49244d471a4eee58a73335377b329a995ed0286777ee94042\
              33e1ad9a070544b4a8a66701d724bded85aab37984ea30f41758be5677ed6ead3"),
        hex(b"1a91ad6d24c49ec18e60f1f7a194328f21ca5110c6f5531a41dbef9d961da5bd56\
              1d9d7cefcd353231a45c515d48523334151c22e8bba0c7d577ef7dd10f91eeef2"),
    ],
];

/// Returns the number of tables that are made together.
fn side(c: &Field) -> usize {
    c.bits / 128
}
/// Batches work on a band of columns at a time, in five runs of elements; the heads of tables lie behind.
fn band(c: &Field) -> usize {
    if c.bits == 521 { 88 } else { 96 }
}
fn part(c: &Field, i: usize, n: usize) -> Run {
    run(BANDS_AT + band(c) * i, n)
}
/// The heads of tables are U = T6 ± T5 ± T4 ± T3 and V = T2 ± T1 ± T0, in rows as c/public.h says.
fn heads(c: &Field, i: usize) -> Run {
    let n = 12 * side(c) + 1;
    run(part(c, HEADS_AT, 0).at + n * i, n)
}

/// Words for the programs of an Extra (65 KiB).
pub const EXTRA_WORDS: usize = 8200;
/// Words for a call of check_claims (264 KiB).
pub const ROOM_WORDS: usize = 2 * (GROUP + 1) / 7 * ENTRIES * 22;

/// The further calls of a curve. Make it once; it is only read after that.
pub struct Extra<'a, const L: usize> {
    of: &'a Curve<'a, L>,
    pub(super) programs: &'a [u64],
    plan: Plan,
}

/// What runs of the programs need beside these. Loops are its methods, since Aeneas takes none over references to
/// references; Extra's methods call themselves instead, to a depth of a few calls.
struct Plan {
    f: Field,
    b: Words,
    start: [usize; EXTRA + 1],
    weigh: [Words; 2],
    end: Words,
    ahead: Words,
}

/// K secret integers in a row, cleared when dropped.
pub struct Secrets<const L: usize, const K: usize>(pub [[u8; L]; K]);

impl<const L: usize, const K: usize> Drop for Secrets<L, K> {
    fn drop(&mut self) {
        wipe(self.0.as_flattened_mut())
    }
}

/// Says \[s\]G = R + \[h\]A, as signatures of Schnorr's kind do, with s and h below n.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Claim<const L: usize> {
    /// A
    pub key: Point<L>,
    /// R
    pub r: Point<L>,
    /// s
    pub s: [u8; L],
    /// h
    pub h: [u8; L],
}

/// Sixteen roots and batches are long enough to run in 512 bits on Emerald and Granite Rapids. Older cores lose the gain
/// to their clock.
fn widened(m: &Memory) -> u64 {
    if m.0[CPU] & (Cpu::MIXED | Cpu::SHORT) as u64 != 0 {
        WIDE
    } else {
        0
    }
}

fn eights(r: Run) -> [Run; 4] {
    [
        r.slice(0, 8),
        r.slice(8, 16),
        r.slice(16, 24),
        r.slice(24, 32),
    ]
}

/// Returns the products of the chains up to place i, which begin in h and go on in l.
fn before(h: Run, l: Run, i: usize) -> Run {
    [h, l][(i > RUN) as usize].slice(i - RUN, i)
}

/// Returns the row of heads for count signs, the first in the top bit of added and 1 for plus.
fn minus_row(added: usize, count: usize) -> usize {
    let mut number = 0;
    for i in 0..count {
        number |= (1 - (added >> (count - 1 - i) & 1)) << i;
    }
    number
}

/// Returns the numbers of a claim, APART bytes apart.
fn spread<const L: usize>(claim: &Claim<L>) -> [[u8; APART]; 6] {
    let (numbers, mut bytes) = (
        [
            claim.key.0[0],
            claim.key.0[1],
            claim.r.0[0],
            claim.r.0[1],
            claim.s,
            claim.h,
        ],
        [[0; APART]; 6],
    );
    for i in 0..6 {
        bytes[i][..L].copy_from_slice(&numbers[i]);
    }
    bytes
}

/// The teeth of a batch: G and the keys (each by its first claim) in rows tables, then the R.
struct Teeth {
    keys: usize,
    rows: usize,
    first: [usize; GROUP + 1],
}

impl Teeth {
    fn point<const L: usize>(&self, claims: &[Claim<L>], i: usize) -> Point<L> {
        if i == 0 {
            spare(0).r
        } else if i < self.keys {
            claims[self.first[i]].key
        } else if i >= 7 * self.rows && i - 7 * self.rows < claims.len() {
            claims[i - 7 * self.rows].r
        } else {
            spare(i % 7 + 1).r
        }
    }
}

fn generator<const L: usize>() -> [Words; 2] {
    let [.., x, y] = PARAMETERS[L / 66];
    [x, y]
}

/// Returns spare claim number v, which has R = \[2^(41v)\]G and h = 0.
fn spare<const L: usize>(v: usize) -> Claim<L> {
    let [x, y] = if v == 0 {
        generator::<L>()
    } else {
        [SPARE[L / 66][2 * v - 2], SPARE[L / 66][2 * v - 1]]
    };
    Claim {
        key: Point([[0; L]; 2]),
        r: Point([to_bytes(&x), to_bytes(&y)]),
        s: to_bytes(&power(41 * v)),
        h: [0; L],
    }
}

/// A comparison of a sum with a point has three outcomes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Outcome {
    Same,
    Different,
    Unknown,
}
use Outcome::*;

/// Returns the run that reads eight digests.
fn eight_digests(field: &Field, length: usize) -> [u64; 25] {
    let (mut op, n) = ([END; 25], length.min(field.bits.div_ceil(8)) as u64);
    let (t2, modulus) = ((SLOT * T2) as u64, (SLOT * N) as u64);
    for i in 0..8 {
        let to = (FIELD_AT + (PARKED.at + 32 + i) * field.unit) as u64;
        op[3 * i] = LOAD | n << 8 | t2 << 16 | ((length * i) as u64) << 48;
        op[3 * i + 1] = REDUCE | t2 << 16 | t2 << 32 | modulus << 48;
        op[3 * i + 2] = SET | 1 << 8 | to << 16 | t2 << 32;
    }
    op
}

impl Program {
    /// Writes what point j of count does in bases.
    fn write_share(&mut self, count: usize, j: usize) {
        let (runs, share) = (eights(STASH), 6 / count);
        for v in share * j..share * (j + 1) {
            if v % share != 0 {
                self.twice(columns_once(&self.field) - (v == 1) as usize);
            }
            self.keep(runs, ONCE_PLACE[v]);
            if v == 0 {
                self.twice(1);
                self.keep(runs, 6);
                self.keep(runs, 7); // not used, but moved
            }
        }
        self.emit(END, 0, 0, 0, 0);
    }

    /// Sets v[0] to zero if all of v is zero, and only then: a² + b² is zero for a = b = 0 alone, since −1 is no square
    /// modulo p ≡ 3 (mod 4).
    fn all_zero(&mut self, v: Run) {
        let mut n = v.n;
        while n > 1 {
            let (a, b) = (v.slice(0, n / 2), v.slice(n - n / 2, n));
            self.sqr(a, a);
            self.sqr(b, b);
            self.add(a, a, b);
            n -= n / 2;
        }
    }

    fn load(&mut self, slot: usize, input: usize, i: usize) {
        let size = self.field.bits.div_ceil(8);
        self.emit(LOAD, size, SLOT * slot, input, size * i)
    }

    /// Computes [k]G for the eight numbers of an input. With z = (F², F³) it then sets the run by of z to its inverses:
    /// one inversion, of the product, and the cofactors. It saves as it goes. Nonces (input 1) are read once, and kept in
    /// the place of N.
    fn eight_sums(
        &mut self,
        s: &Shape,
        input: usize,
        by: usize,
        words: &mut [u64],
        mut at: usize,
    ) -> usize {
        let (z, others) = (PARKED.slice(8 * by, 8 * by + 8), run(POINTS, 8));
        for i in 0..8 {
            self.load(T0, input, i);
            self.word_op(CHECK, 0, 0, T0, N);
            if input == 1 {
                self.set(PARKED.elem(8 + i), T0);
            }
            self.wmul(T0, HALF);
            self.sum(s, [T0; 2], RESULT, by == 3, s, false);
            for j in 0..4 {
                if j != 1 || input == 0 {
                    self.mov(PARKED.elem(8 * j + i), RESULT.elem(j));
                }
            }
            at = self.save(words, at);
        }
        self.cofactors(Frame(others.at + others.n), others, RESULT.elem(0), z);
        self.get(T3, RESULT.elem(0));
        self.word_op(CHECK, 0, 0, T3, P);
        self.invert(T3, T3, P, false);
        self.set(RESULT.elem(0), T3);
        self.mul(z, others, RESULT.elem(0));
        at
    }

    /// Writes the first sixteen parked elements in pairs, clears the elements, and ends.
    fn store_eight(&mut self) {
        let size = self.field.bits.div_ceil(8);
        for i in 0..16 {
            self.get(T0, PARKED.elem(i));
            self.emit(STORE, size, size * (2 * (i % 8) + i / 8), SLOT * T0, 0);
        }
        for j in 0..(CAPACITY - 9).div_ceil(248) {
            let i = 1 + 248 * j;
            self.mov(run(i, (CAPACITY - 8 - i).min(248)), NOUGHT);
        }
        self.emit(END, 1, 0, 0, 0);
    }

    /// With R = 2^(64·words), the product of k[0] to k[i] over R^i waits in products[i]. INVERT takes the last to
    /// R^8/(2·k[0]···k[7]), which gives up one k after the other.
    fn eight_signatures(&mut self) {
        let (x, n, digests, products) = (
            PARKED.slice(0, 8),
            PARKED.slice(8, 16),
            PARKED.slice(32, 40),
            PARKED.slice(40, 48),
        );
        self.mul(x, x, PARKED.slice(16, 24));
        for i in 0..8 {
            self.get(if i > 0 { T0 } else { T1 }, n.elem(i));
            if i > 0 {
                self.wmul(T1, T0);
            }
            self.set(products.elem(i), T1);
        }
        self.word_op(WADD, 0, HALF, T1, ZERO);
        self.invert(HALF, HALF, N, false);
        self.word_op(WADD, 0, HALF, HALF, HALF);
        self.word_op(REDUCE, 0, HALF, HALF, N);
        for j in 0..8 {
            let i = 7 - j;
            self.load(T1, 0, i);
            self.word_op(CHECK, 0, 0, T1, N);
            self.wmul(T1, RR);
            self.get(T0, x.elem(i));
            self.word_op(REDUCE, 0, T0, T0, N); // r
            self.word_op(CHECK, 0, 0, T0, N);
            self.set(x.elem(i), T0);
            self.wmul(T1, T0);
            self.get(T2, digests.elem(i));
            self.word_op(WADD, 0, T1, T1, T2);
            self.word_op(REDUCE, 0, T1, T1, N);
            if i > 0 {
                self.get(T2, products.elem(i - 1));
                self.wmul(T1, T2);
            }
            self.wmul(T1, HALF); // s = (e + r·d)/k
            self.word_op(CHECK, 0, 0, T1, N);
            if i > 0 {
                self.get(T0, n.elem(i));
                self.wmul(HALF, T0);
            }
            self.set(n.elem(i), T1);
        }
        self.store_eight();
    }

    /// Fails unless the numbers of a claim are below p and n, and leaves x + 1 and y + 1 of the key in T0 and T1.
    fn write_range(&mut self) {
        for j in 0..6 {
            let i = 5 - j;
            if i == 5 || i == 3 {
                self.word_op(WADD, 0, T2, if i == 5 { N } else { P }, ONE);
            }
            self.emit(
                LOAD,
                self.field.bits.div_ceil(8),
                SLOT * (T0 + i % 2),
                0,
                APART * i,
            );
            self.word_op(WADD, 0, T0 + i % 2, T0 + i % 2, ONE);
            self.word_op(CHECK, 0, 0, T0 + i % 2, T2);
        }
        self.emit(END, 0, 0, 0, 0);
    }

    /// Adds u·h/2 to T1 and u·s/2 to T2, for u = 2t + 1 − 2^l, the random t and the length l of a weight. It finds
    /// n + 1 − 2^l in T3 and R²/2 in BY, for R = 2^(64·words).
    fn write_weigh(&mut self) {
        self.emit(LOAD, 16, SLOT * WEIGHT, 1, 0);
        self.word_op(WADD, 0, WEIGHT, WEIGHT, WEIGHT);
        self.word_op(WADD, 0, WEIGHT, WEIGHT, T3);
        self.word_op(REDUCE, 0, WEIGHT, WEIGHT, N);
        self.wmul(WEIGHT, BY);
        for i in 0..2 {
            self.emit(
                LOAD,
                self.field.bits.div_ceil(8),
                SLOT * T0,
                0,
                APART * (5 - i),
            );
            self.wmul(T0, WEIGHT);
            self.word_op(WADD, 0, T1 + i, T1 + i, T0);
            self.word_op(REDUCE, 0, T1 + i, T1 + i, N);
        }
        self.emit(END, 0, 0, 0, 0);
    }

    /// Adds n affine points (x2, y2) to (x, y) in six products each. Three of them invert h = x − x2 by Montgomery's
    /// trick, in RUN chains side by side.
    fn row(&mut self, mut f: Frame, n: usize) {
        let c = self.field;
        let [x, y, h, m, l] = [
            part(&c, 0, n),
            part(&c, 1, n),
            part(&c, 2, n),
            part(&c, 3, n),
            part(&c, 4, n),
        ];
        let (u, q) = (l.slice(0, RUN), self.take(&mut f, 1));
        self.linear(LESS, h, x, h);
        self.linear(MINUS, m, m, y);
        for j in 1..n / RUN {
            let i = RUN * j;
            self.mul(l.slice(i, i + RUN), before(h, l, i), h.slice(i, i + RUN));
        }
        self.cofactors(f, u, q, l.slice(n - RUN, n));
        self.mul(MET, MET, q);
        self.get(T3, q);
        self.invert(T3, T3, P, true);
        self.set(q, T3);
        self.mul(u, u, q);
        for j in 1..n / RUN {
            let i = n - RUN * j; // u inverts the product up to h[i], and l[i] becomes 1/h[i]
            self.mul(l.slice(i, i + RUN), before(h, l, i), u);
            self.mul(u, u, h.slice(i, i + RUN));
        }
        self.mul(m, m, l); // minus the slope
        self.add(l, x, x);
        self.sub(l, l, h); // x + x2
        self.sqr(h, m);
        self.sub(h, h, l);
        self.linear(LESS, l, h, x);
        self.mov(x, h);
        self.mul(m, m, l);
        self.sub(y, m, y);
        self.emit(END, 0, 0, 0, 0);
    }

    fn write_heads(&mut self, mut f: Frame) {
        const PLACE: [usize; 7] = [5, 3, 1, 6, 4, 2, 0]; // T6, T2; T5, T1; T4, T0; T3
        let (g, all, z) = (
            side(&self.field),
            [heads(&self.field, 0), heads(&self.field, 1)],
            self.take(&mut f, 2),
        );
        let (mut t, mut grown, mut third) = ([NONE; 2], [NONE; 2], [NONE; 2]);
        for i in 0..2 {
            [t[i], grown[i], third[i]] = self.takes(&mut f, [7 * g + 1, 8 * g, 4 * g]);
            for j in 0..7 * g {
                self.emit(
                    LOAD,
                    self.field.bits.div_ceil(8),
                    SLOT * T0,
                    0,
                    APART * (2 * j + i),
                );
                self.set(t[i].elem(g * PLACE[j % 7] + j / 7), T0);
            }
            self.mov(t[i].elem(7 * g), UNITY);
        }
        let (x, n, y, nn) = (
            t[0].slice(0, 7 * g),
            t[1].slice(0, 7 * g),
            all[0].slice(0, 7 * g),
            all[1].slice(0, 7 * g),
        );
        self.add(n, n, n);
        self.cubic(f, y, x);
        self.sqr(nn, n);
        self.sub(y, y, nn);
        self.mov(y.elem(y.n), OFF);
        self.all_zero(y.slice(0, y.n + 1));
        self.sub(OFF, y.elem(0), NOUGHT); // carries
        for i in 0..2 {
            self.mov(grown[i].slice(0, 2 * g), t[i].slice(0, 2 * g));
        }
        self.grow(
            f,
            [
                grown[0],
                grown[1],
                t[0].slice(2 * g, x.n + 1),
                t[1].slice(2 * g, x.n + 1),
            ],
            2 * g,
            2,
        );
        for i in 0..2 {
            for j in 0..8 {
                let to = g * (j % 2 * 8 + j / 2);
                self.mov(all[i].slice(to, to + g), grown[i].slice(g * j, g * j + g));
            }
            self.mov(all[i].elem(12 * g), t[i].elem(7 * g));
            self.mov(third[i], t[i].slice(6 * g, 7 * g));
        }
        let pairs = [
            all[0].slice(0, 8 * g),
            all[1].slice(0, 8 * g),
            third[0],
            third[1],
        ];
        self.level(
            f,
            pairs,
            [
                all[0].slice(8 * g, 12 * g + 1),
                all[1].slice(8 * g, 12 * g + 1),
            ],
            1,
        );
        for i in 0..2 {
            self.add(z.elem(i), all[i].elem(12 * g), all[i].elem(12 * g));
        }
        self.sub(z.elem(1), z.elem(1), NOUGHT); // carries; with both powers doubled, affine gives y and not 2y
        self.mul(MET, MET, z.elem(1));
        self.affine(all[0].slice(0, 12 * g), all[1].slice(0, 12 * g), z, true);
        self.emit(END, 0, 0, 0, 0);
    }

    /// Makes n entries from number first on. Bit v of an entry's number is set if T[v] is added. Bits 5 to 3 name U, and
    /// bits 2 to 0 name ±V, of which eight holds all.
    fn write_entries(&mut self, f: Frame, first: usize, n: usize) {
        let (c, g, eight) = (self.field, side(&self.field), run(16, 8));
        for i in 0..2 {
            for block in 0..n / 8 {
                let at = 8 * block;
                let (table, high) = ((first + at) / ENTRIES, (first + at) / 8 % 8);
                for low in 0..if at == 0 || high == 0 { 8 } else { 0 } {
                    let v = heads(&c, i).elem(
                        g * (8 + minus_row(if low & 4 != 0 { low } else { 7 - low }, 2)) + table,
                    );
                    if i == 1 && low & 4 == 0 {
                        self.sub(eight.elem(low), NOUGHT, v);
                    } else {
                        self.mov(eight.elem(low), v);
                    }
                }
                let u = minus_row(high, 3);
                self.mov(
                    part(&c, SUM_X + i, n).slice(at, at + 8),
                    heads(&c, i).elem(g * u + table),
                );
                self.mov(part(&c, NEXT_X + i, n).slice(at, at + 8), eight);
            }
        }
        self.row(f, n);
    }

    fn write_batch(&mut self, words: &mut [u64], start: &mut [usize; EXTRA + 1]) -> usize {
        let (c, f) = (self.field, Frame(FIRST));
        let (k, all) = (band(&c), ENTRIES * side(&c));
        let rest = k / 8 - PIECE_BYTES;
        self.begin();
        self.mov(OFF, NOUGHT);
        self.mov(MET, UNITY);
        self.mov(RESULT.slice(2, 4), UNITY);
        self.emit(END, 0, 0, 0, 0);
        start[HEADS] = self.save(words, start[OPEN]);
        self.write_heads(f);
        let mut at = self.save(words, start[HEADS]);
        for j in 0..all.div_ceil(k) {
            start[TABLES + j] = at;
            self.write_entries(f, k * j, k.min(all - k * j));
            at = self.save(words, at);
        }
        start[SIGNS] = at;
        self.word_op(WADD, 0, T0, T0, T1);
        self.emit(STORE, c.bits.div_ceil(8), 0, SLOT * T0, 0);
        self.emit(END, 0, 0, 0, 0);
        start[PIECES] = self.save(words, start[SIGNS]);
        self.emit(DIGITS, 8 * PIECE_BYTES, 0, SLOT * T0, 6 << 8);
        self.emit(DIGITS, 8 * rest, 8 * PIECE_BYTES, SLOT * T1, 6 << 8);
        self.emit(END, 0, 0, 0, 0);
        start[ROW] = self.save(words, start[PIECES]);
        self.row(f, k);
        start[CLOSE] = self.save(words, start[ROW]);
        self.get(T0, OFF);
        self.get(T1, MET);
        self.emit(END, 0, 0, 0, 0);
        start[JOIN] = self.save(words, start[CLOSE]);
        self.add(part(&c, NEXT_X, k), part(&c, SUM_Y, k), part(&c, SUM_Y, k));
        self.join(
            Frame(part(&c, CHAIN, 0).at),
            RESULT,
            part(&c, SUM_X, k),
            part(&c, NEXT_X, k),
            true,
            true,
        );
        self.emit(END, 0, 0, 0, 0);
        self.save(words, start[JOIN])
    }

    /// Completes n points from their compressed form, with x below p (catalogue, decompress). It fails if one does not
    /// exist. For h = y/2 modulo p, y is odd if and only if h ≥ (p + 1)/2, which REDUCE then takes off. No point has y = 0.
    fn write_lift(&mut self, n: usize) {
        let (size, two, four, mut f) = (self.field.bits.div_ceil(8), WORK, WORK + 1, Frame(FIRST));
        self.begin();
        let [x, a, y, sign, k, t] = self.takes(&mut f, [n, n, n, n, 1, n]);
        self.word_op(WADD, 0, two, ONE, ONE);
        self.word_op(WADD, 0, four, two, two);
        for i in 0..n {
            self.emit(LOAD, size, SLOT * T0, 0, pitch(size) * i + 1);
            self.set(x.elem(i), T0);
            self.emit(LOAD, 1, SLOT * T0, 0, pitch(size) * i);
            self.word_op(CHECK, 0, 0, ONE, T0);
            self.word_op(CHECK, 0, 0, T0, four);
            self.set(sign.elem(i), T0);
        }
        self.cubic(f, a, x);
        self.root(f, y, a); // ±2y
        self.sqr(x, y);
        self.sub(x, x, a);
        self.all_zero(x);
        self.get(T0, x.elem(0));
        self.word_op(WADD, 0, T0, T0, ONE);
        self.word_op(CHECK, 0, 0, T0, two);
        self.set(k, HALF_Y);
        self.mul(y, y, k);
        self.mul(a, y, k);
        for i in 0..n {
            self.get(T0, a.elem(i));
            self.word_op(REDUCE, 0, T0, T0, HALF_Y);
            self.set(x.elem(i), T0);
        }
        self.sub(a, a, x); // 0 or 1/2
        self.add(a, a, a);
        self.add(a, a, a);
        self.mov(t, UNITY);
        self.sub(a, t, a); // −1 if y is odd
        self.word_op(WADD, 0, T0, four, ONE);
        self.set(k, T0);
        self.mov(t, k);
        self.add(sign, sign, sign);
        self.sub(sign, t, sign); // −1 if it is to be odd
        self.mul(y, y, a);
        self.mul(y, y, sign);
        for i in 0..n {
            self.emit(LOAD, size, SLOT * T0, 0, pitch(size) * i + 1); // all input is read before the first output
            self.set(x.elem(i), T0);
        }
        for i in 0..n {
            self.get(T0, x.elem(i));
            self.emit(STORE, size, 2 * size * i, SLOT * T0, 0);
            self.get(T0, y.elem(i));
            self.emit(STORE, size, 2 * size * i + size, SLOT * T0, 0);
        }
        self.emit(END, 0, 0, 0, 0);
    }

    fn write_extra(&mut self, shapes: &[Shape; 4], words: &mut [u64]) -> [usize; EXTRA + 1] {
        let ([_, secret, once, alone], mut start) = (shapes, [0; EXTRA + 1]);
        self.begin();
        self.scalar(T0, 0);
        self.wmul(T0, HALF);
        self.multiple(once, T0, false, true, false);
        self.store(true, 1);

        start[BASES] = self.save(words, start[MULTIPLY]);
        let mut f = Frame(PLANE.at + PLANE.n); // the places of new_comb, so that write_once finds the points
        let [over, runs] = self.takes(&mut f, [2, 32]);
        self.mov(runs, STASH);
        self.once_from(f, eights(runs), over);
        self.emit(END, 0, 0, 0, 0);

        start[HALVES] = self.save(words, start[BASES]);
        // T1 has the signs themselves
        let signs = Shape {
            offset: ZERO,
            ..*once
        };
        start[HALVES_SUM] = start[HALVES] + self.sum(alone, [T2, T1], RESULT, true, &signs, true);
        self.get(T3, RESULT.elem(2));
        self.emit(END, 0, 0, 0, 0);

        start[EQUAL] = self.save(words, start[HALVES]);
        let xn = SECOND.slice(0, 2);
        self.set(xn.elem(0), T0);
        self.set(xn.elem(1), T1);
        self.add(xn.elem(1), xn.elem(1), xn.elem(1));
        self.mul(xn, xn, RESULT.slice(2, 4));
        self.sub(xn, xn, RESULT.slice(0, 2));
        self.all_zero(xn);
        self.get(T3, xn.elem(0));
        self.get(T2, RESULT.elem(2));
        self.emit(END, 0, 0, 0, 0);

        start[EIGHT_KEYS] = self.save(words, start[EQUAL]);
        let (x, n, z) = (
            PARKED.slice(0, 8),
            PARKED.slice(8, 16),
            PARKED.slice(16, 32),
        );
        self.begin();
        let at = self.eight_sums(secret, 0, 3, words, start[EIGHT_KEYS]);
        self.mul(PARKED.slice(8, 24), PARKED.slice(8, 24), z.slice(8, 16)); // 2y and 1/F
        self.sqr(z.slice(0, 8), z.slice(0, 8));
        self.mul(x, x, z.slice(0, 8));
        self.set(RESULT.elem(0), HALF_Y);
        self.mul(n, n, RESULT.elem(0));
        self.store_eight();

        start[EIGHT_SIGNATURES] = self.save(words, at);
        self.begin();
        let at = self.eight_sums(secret, 1, 2, words, start[EIGHT_SIGNATURES]);
        self.eight_signatures();
        start[RANGE] = self.save(words, at);
        self.write_range();
        start[WEIGH] = self.save(words, start[RANGE]);
        self.write_weigh();
        start[OPEN] = self.save(words, start[WEIGH]);
        start[LIFT] = self.write_batch(words, &mut start);
        for i in 0..4 {
            self.write_lift(LIFTED[i]);
            start[LIFT + i + 1] = self.save(words, start[LIFT + i]);
        }
        for i in 0..11 {
            let count = SHARED[i];
            self.write_share(count, SHARES + i - first_share(count));
            start[SHARES + i + 1] = self.save(words, start[SHARES + i]);
        }
        start
    }

    /// Sets y = 4·(x³ − 3x + b), for 4b in T3.
    fn cubic(&mut self, mut f: Frame, y: Run, x: Run) {
        let [k, t] = self.takes(&mut f, [1, x.n]);
        self.add(k, UNITY, UNITY);
        self.add(k, k, UNITY);
        self.mov(t, k);
        self.sqr(y, x);
        self.sub(y, y, t);
        self.mul(y, y, x);
        self.add(y, y, y);
        self.add(y, y, y);
        self.set(k, T3);
        self.mov(t, k);
        self.add(y, y, t);
    }

    /// Sets d = a^(2^k)·by, or a^(2^k) if by is empty.
    fn squares(&mut self, d: Run, a: Run, k: usize, by: Run) {
        self.sqr(d, a);
        for _ in 0..(k - 1) % 4 {
            self.sqr(d, d);
        }
        if k > 4 {
            self.emit(REPEAT, (k - 1) / 4, 0, 0, 0);
            for _ in 0..4 {
                self.sqr(d, d);
            }
            self.emit(NEXT, 0, 0, 0, 0);
        }
        if by.n > 0 {
            self.mul(d, d, by);
        }
    }

    /// Sets y = a^((p + 1)/4), a root of a if it has one (chapter 7). On P-521 the exponent is 2^519. On P-384 it has 255
    /// ones, a zero, 32 ones, 63 zeros, a one and 30 zeros; xk below is the power by k ones.
    fn root(&mut self, mut f: Frame, y: Run, a: Run) {
        if self.field.bits == 521 {
            return self.squares(y, a, 519, NONE);
        }
        let [u, v, t] = self.takes(&mut f, [a.n; 3]);
        self.squares(u, a, 1, a); // x2
        self.squares(v, u, 1, a); // x3
        self.squares(t, v, 3, v); // x6
        self.squares(y, t, 6, t); // x12
        self.squares(y, y, 3, v); // x15
        self.mov(v, y);
        self.squares(t, v, 15, v); // x30
        self.squares(y, t, 2, u); // x32
        self.mov(u, y);
        self.squares(y, t, 30, t); // x60
        self.squares(t, y, 60, y); // x120
        self.squares(y, t, 120, t); // x240
        self.squares(y, y, 15, v); // x255
        self.squares(y, y, 33, u);
        self.squares(y, y, 64, a);
        self.squares(y, y, 30, NONE);
    }
}

fn pitch(size: usize) -> usize {
    (size + 8) / 8 * 8
}

fn below(x: &Words, m: &Words) -> bool {
    sub(x, m).1 != 0
}

fn to_bytes<const L: usize>(x: &Words) -> [u8; L] {
    let mut b = [0; L];
    for i in 0..L {
        b[L - 1 - i] = (x[i / 8] >> (i % 8 * 8)) as u8;
    }
    b
}

// Numbers with a sign are held modulo 2^576.
fn negative(x: &Words) -> bool {
    x[8] >> 63 == 1
}

fn negate(x: &Words) -> Words {
    sub(&[0; 9], x).0
}

fn size_of(x: &Words) -> Words {
    if negative(x) { negate(x) } else { *x }
}

fn length_of(x: &Words) -> usize {
    let mut length = 0;
    for i in 0..9 {
        if x[i] != 0 {
            length = 64 * i + 64 - x[i].leading_zeros() as usize;
        }
    }
    length
}

/// Returns the 64 bits of x from place k < 512 on.
fn bits_at(x: &Words, k: usize) -> u64 {
    x[k / 64] >> (k % 64) | x[k / 64 + 1] << 1 << (63 - k % 64)
}

/// Sets the bits of y in x from place k on.
fn or_at(x: &mut Words, k: usize, y: u64) {
    x[k / 64] |= y << (k % 64);
    if k < 512 {
        x[k / 64 + 1] |= y >> 1 >> (63 - k % 64);
    }
}

/// Returns a·x − b·y.
fn combine(a: u64, x: &Words, b: u64, y: &Words) -> Words {
    let (mut plus, mut minus, mut up, mut down) = ([0; 9], [0; 9], 0u128, 0u128);
    for i in 0..9 {
        up = (up >> 64) + a as u128 * x[i] as u128;
        down = (down >> 64) + b as u128 * y[i] as u128;
        (plus[i], minus[i]) = (up as u64, down as u64);
    }
    sub(&plus, &minus).0
}

fn shift_left(mut x: Words, mut k: usize) -> Words {
    while k > 0 {
        let step = k.min(63);
        (x, k) = (combine(1 << step, &x, 0, &x), k - step);
    }
    x
}

/// Returns s and t with a = ±(s[0]·a₀ − t[0]·b₀) and b = ±(s[1]·a₀ − t[1]·b₀), once b is below least.
fn quotients(mut a: u64, mut b: u64, least: u64) -> [[u64; 2]; 2] {
    let (mut s, mut t) = ([1, 0], [0, 1]);
    while b >= least {
        let q = a / b;
        (a, b, s, t) = (
            b,
            a - q * b,
            [s[1], s[0] + q * s[1]],
            [t[1], t[0] + q * t[1]],
        );
    }
    [s, t]
}

/// Returns s·x − t·y for the pairs x and y, or its negative if that begins with a number below zero.
fn upright(s: u64, x: &[Words; 2], t: u64, y: &[Words; 2]) -> [Words; 2] {
    let (u, v) = (combine(s, &x[0], t, &y[0]), combine(s, &x[1], t, &y[1]));
    if negative(&u) {
        [negate(&u), negate(&v)]
    } else {
        [u, v]
    }
}

/// One turn of shorten on the pairs x and y, the longer first.
fn turn(mut x: [Words; 2], y: [Words; 2], h: usize) -> [[Words; 2]; 2] {
    let k = length_of(&x[0]) - 63;
    let (a, b, least) = (
        bits_at(&x[0], k),
        bits_at(&y[0], k),
        1 << (32 + h.saturating_sub(k + 32)),
    );
    if b < least {
        let j = k + 62 - length_of(&y[0]); // a long quotient: take off 2^j·y
        x = [
            sub(&x[0], &shift_left(y[0], j)).0,
            sub(&x[1], &shift_left(y[1], j)).0,
        ];
    }
    let [s, t] = quotients(a, b, least);
    let (x, y) = (upright(s[0], &x, t[0], &y), upright(s[1], &x, t[1], &y));
    if below(&x[0], &y[0]) { [y, x] } else { [x, y] }
}

/// Looks for a short pair u ≡ v·k modulo n, with 0 ≤ u < 2^h, by Euclid's algorithm from the pairs (n, 0) and (k, 1).
/// Quotients come from the top words (Lehmer) and may be wrong. The caller checks the result.
fn shorten(n: &Words, k: &Words, h: usize) -> (Words, Words) {
    let (mut x, mut y, mut turns) = ([*n, [0; 9]], [*k, power(0)], 0);
    while length_of(&y[0]) > h && turns < 400 {
        [x, y] = turn(x, y, h);
        turns += 1;
    }
    (y[0], y[1])
}

fn minus(x: &Words, y: &Words, n: &Words) -> Words {
    let (z, borrow) = sub(x, y);
    if borrow != 0 { add(&z, n) } else { z }
}

/// Takes a, below 2^h in size, to ⌊(a + 2^h)/2⌋. Its bits are the signs in a sum Σ ±2^i over i < h, which is a if that is
/// odd and else a + 1.
fn signs(a: &Words, h: usize) -> Words {
    shift_right(add(a, &power(h)), 1)
}

impl<'a, const L: usize> Curve<'a, L> {
    /// Writes the programs of the further calls to EXTRA_WORDS words. Fails if there are fewer.
    pub fn extend(&'a self, words: &'a mut [u64], w: &mut Work) -> Result<Extra<'a, L>, Error> {
        check(words.len() >= EXTRA_WORDS)?;
        w.p.open(self.c.field, false);
        let start = w.p.write_extra(&self.c.shapes, words);
        let (c, n) = (&self.c.field, number(&self.c.constants, SLOT * N));
        let weigh = [
            add(&sub(&n, &power(WEIGHT_BANDS * band(c))).0, &power(0)),
            power_of_two(128 * L.div_ceil(8) - 1, &n),
        ];
        let end = minus(
            &shift_right(add(&n, &power(0)), 1),
            &power_of_two(8 * L, &n),
            &n,
        ); // (1 − 2·2^places)/2
        let ahead = number(&self.c.constants, SLOT * self.c.shapes[ONCE].offset);
        Ok(Extra {
            of: self,
            programs: &words[..start[EXTRA]],
            plan: Plan {
                f: *c,
                b: self.c.b,
                start,
                weigh,
                end,
                ahead,
            },
        })
    }

    /// Fails unless the point lies on the curve.
    pub fn check_point(&self, w: &mut Work, point: &Point<L>) -> Result<(), Error> {
        self.enter(self.c.memory(&mut w.p), point.words(), &[0; 32])
    }

    /// Reads a number below n, and multiplies it by by/2^(64·words).
    fn halved(&self, bytes: &[u8; L], by: &Words) -> Result<Words, Error> {
        let k = from_bytes(bytes);
        check(below(&k, &number(&self.c.constants, SLOT * N)))?;
        Ok(self.times(&k, by))
    }

    fn times(&self, x: &Words, y: &Words) -> Words {
        product(x, y, &self.c.constants[SLOT * N..], L.div_ceil(8))
    }

    /// Returns |v|·2^(64·words) if u ≡ v·k modulo n, both are below 2^h in size, and one is odd. Then v is not zero, since u
    /// would be an odd multiple of n.
    pub(super) fn short_pair(&self, u: &Words, v: &Words, k: &Words, h: usize) -> Option<Words> {
        let size = size_of(v);
        if length_of(u) > h || length_of(&size) > h || (u[0] | v[0]) & 1 == 0 {
            return None;
        }
        let size = self.times(&size, &number(&self.c.constants, SLOT * RR));
        if self.times_v(k, v, &size) != *u {
            return None;
        }
        Some(size)
    }

    /// Returns x·v modulo n, for the size of v that short_pair returns.
    fn times_v(&self, x: &Words, v: &Words, size: &Words) -> Words {
        let product = self.times(x, size);
        if negative(v) {
            minus(&[0; 9], &product, &number(&self.c.constants, SLOT * N))
        } else {
            product
        }
    }
}

impl Plan {
    fn run(
        &self,
        words: &[u64],
        program: usize,
        m: &mut Memory,
        tables: &[u64],
        input: (&[u8], &[u8]),
        out: &mut [u8],
    ) -> bool {
        let passed = self
            .f
            .run(&words[self.start[program]..], m, tables, input, out);
        m.0[PACE] &= !COLD;
        passed
    }

    fn step(&self, words: &[u64], program: usize, m: &mut Memory) {
        self.run(words, program, m, &[], (&[], &[]), &mut []);
    }

    fn on_claim<const L: usize>(
        &self,
        words: &[u64],
        program: usize,
        m: &mut Memory,
        claim: &Claim<L>,
        bits: &[u8],
    ) -> bool {
        self.run(
            words,
            program,
            m,
            &[],
            (spread(claim).as_flattened(), bits),
            &mut [],
        )
    }

    fn write_signs(&self, words: &[u64], m: &mut Memory, half: Words, signs: &mut [u8]) {
        m.set_slot(T0, half);
        self.run(words, SIGNS, m, &[], (&[], &[]), signs);
    }

    /// Completes the points by program number which, and repeats them to fill its places.
    fn lift_some<const L: usize>(
        &self,
        words: &[u64],
        m: &mut Memory,
        which: usize,
        points: &mut [Point<L>],
        compressed: &[u8],
    ) -> Result<(), Error> {
        let (mut input, mut out, n, mut ok) = ([0; 16 * 72], [0; 16 * 132], points.len(), true);
        for i in 0..LIFTED[which] {
            let from = &compressed[(L + 1) * (i % n)..(L + 1) * (i % n + 1)];
            ok &= below(&from_bytes(&from[1..]), &m.slot(P));
            input[pitch(L) * i..pitch(L) * i + L + 1].copy_from_slice(from);
        }
        check(ok)?;
        m.set_slot(T3, self.b);
        if which == 3 {
            m.0[PACE] |= widened(m);
        }
        check(self.run(
            words,
            LIFT + which,
            m,
            &[],
            (&input, &[]),
            &mut out[..2 * L * LIFTED[which]],
        ))?;
        for i in 0..2 * n {
            points[i / 2].0[i % 2].copy_from_slice(&out[L * i..L * (i + 1)]);
        }
        Ok(())
    }

    /// In lanes, two or three points take four places, and five to seven take eight.
    fn lift_all<const L: usize>(
        &self,
        words: &[u64],
        c: &Parameters,
        p: &mut Program,
        points: &mut [Point<L>],
        compressed: &[u8],
    ) -> Result<(), Error> {
        check(compressed.len() == (L + 1) * points.len())?;
        let ([four, eight], mut i) = (if self.f.unit == 1 { [2, 5] } else { [4, 8] }, 0);
        let mut ok = true;
        while ok && i < points.len() {
            let left = points.len() - i;
            let which = (left >= four) as usize + (left >= eight) as usize + (left >= 16) as usize;
            let end = i + left.min(LIFTED[which]);
            ok = self
                .lift_some(
                    words,
                    c.memory(p),
                    which,
                    &mut points[i..end],
                    &compressed[(L + 1) * i..(L + 1) * end],
                )
                .is_ok();
            i = end;
        }
        check(ok)
    }

    /// Makes count tables, at most side, from number i on.
    fn tables<const L: usize>(
        &self,
        words: &[u64],
        m: &mut Memory,
        tables: &mut [u64],
        teeth: &Teeth,
        claims: &[Claim<L>],
        [i, count]: [usize; 2],
    ) {
        let (c, mut bytes) = (&self.f, [[0; APART]; 4 * 7 * 2]);
        for j in 0..7 * side(c) {
            let point = teeth.point(claims, 7 * i + j);
            bytes[2 * j][..L].copy_from_slice(&point.0[0]);
            bytes[2 * j + 1][..L].copy_from_slice(&point.0[1]);
        }
        m.set_slot(T3, self.b);
        self.run(words, HEADS, m, &[], (bytes.as_flattened(), &[]), &mut []);
        for j in 0..(ENTRIES * count).div_ceil(band(c)) {
            let n = band(c).min(ENTRIES * side(c) - band(c) * j);
            self.step(words, TABLES + j, m);
            c.table(
                m,
                part(c, SUM_X, n),
                part(c, SUM_Y, n),
                tables,
                ENTRIES * i + band(c) * j,
                0,
                false,
            );
        }
    }

    /// Reads row i in the band from byte low on.
    fn columns<const L: usize>(
        &self,
        words: &[u64],
        m: &mut Memory,
        tables: &[u64],
        signs: &[[u8; L]],
        i: usize,
        low: usize,
    ) {
        let c = &self.f;
        let (bytes, first) = (band(c) / 8, if i > 0 { NEXT_X } else { SUM_X });
        let (rest, mut piece) = (bytes - PIECE_BYTES, [[0; 7 * PIECE_BYTES]; 2]);
        for v in 0..7 {
            let (from, end) = (&signs[7 * i + v], L - low);
            piece[0][PIECE_BYTES * (6 - v)..PIECE_BYTES * (7 - v)]
                .copy_from_slice(&from[end - PIECE_BYTES..end]);
            piece[1][rest * (6 - v)..rest * (7 - v)]
                .copy_from_slice(&from[end - bytes..end - PIECE_BYTES]);
        }
        m.set_slot(T0, from_bytes(&piece[0]));
        m.set_slot(T1, from_bytes(&piece[1][..7 * rest]));
        self.step(words, PIECES, m);
        c.pick(
            m,
            part(c, first, band(c)),
            part(c, first + 1, band(c)),
            &tables[i * ENTRIES * c.entry..],
            ENTRIES,
            0,
        );
    }

    /// Finds the teeth and writes their signs. half\[j\] gathers half the scalar of key j, and T2 minus that of G. The
    /// weight is −u, so that R has the random bits as signs.
    fn weigh<const L: usize>(
        &self,
        words: &[u64],
        m: &mut Memory,
        claims: &[Claim<L>],
        random: &[[u8; 16]],
        signs: &mut [[u8; L]],
    ) -> Result<Teeth, Error> {
        let (count, n, mut half) = (claims.len(), m.slot(N), [[0; 9]; GROUP + 1]);
        let (mut good, mut keys, mut first, mut key_of) = (true, 1, [0; GROUP + 1], [0; GROUP + 1]);
        for i in 0..count {
            let j = key_among(claims, &first[..keys], i);
            good &= self.on_claim(words, RANGE, m, &claims[i], &[]);
            if j == keys {
                (first[j], keys) = (i, j + 1);
            }
            key_of[i] = j;
        }
        check(good)?;
        let rows = keys.div_ceil(7);
        m.set_slot(T2, [0; 9]);
        m.set_slot(T3, self.weigh[0]);
        m.set_slot(BY, self.weigh[1]);
        for i in 0..count.next_multiple_of(7) {
            let (claim, bits) = if i < count {
                (claims[i], random[i])
            } else {
                (spare(i % 7 + 1), [0; 16])
            };
            m.set_slot(T1, half[key_of[i]]);
            self.on_claim(words, WEIGH, m, &claim, &bits);
            half[key_of[i]] = m.slot(T1);
            signs[7 * rows + i][L - 16..].copy_from_slice(&bits);
        }
        half[0] = plus(&sub(&n, &m.slot(T2)).0, &self.end, &n);
        m.set_slot(T1, shift_right(sub(&power(8 * L), &n).0, 1)); // 2k − n has the bits of k + (2^places − 1 − n)/2 as signs
        for j in 0..7 * rows {
            self.write_signs(words, m, half[j], &mut signs[j]);
        }
        Ok(Teeth { keys, rows, first })
    }

    /// Adds up the rows of a group on the point at start, and leaves OFF and MET in T0 and T1.
    fn sum<const L: usize>(
        &self,
        words: &[u64],
        m: &mut Memory,
        tables: &mut [u64],
        start: &[u64],
        claims: &[Claim<L>],
        random: &[[u8; 16]],
    ) -> Result<(), Error> {
        let (c, mut signs) = (&self.f, [[0; L]; 2 * (GROUP + 1)]);
        let teeth = self.weigh(words, m, claims, random, &mut signs)?;
        let (g, bands, wide) = (side(c), 8 * L / band(c), !m.0[PACE] & widened(m));
        let all = teeth.rows + claims.len().div_ceil(7);
        m.0[PACE] |= wide; // but not for JOIN, which has four lanes to fill
        self.step(words, OPEN, m);
        for i in 0..all.div_ceil(g) {
            self.tables(
                words,
                m,
                tables,
                &teeth,
                claims,
                [g * i, g.min(all - g * i)],
            );
        }
        m.0[DIGITS_AT] = 0;
        c.pick(m, RESULT.elem(0), RESULT.elem(1), start, 1, 0);
        for j in 0..bands {
            let below = bands - 1 - j;
            for i in 0..if below < WEIGHT_BANDS {
                all
            } else {
                teeth.rows
            } {
                self.columns(words, m, tables, &signs, i, band(c) / 8 * below);
                if i > 0 {
                    self.step(words, ROW, m);
                }
            }
            m.0[PACE] ^= wide;
            self.step(words, JOIN, m);
            m.0[PACE] ^= wide;
        }
        self.step(words, CLOSE, m);
        Ok(())
    }
}

/// Returns the number of the key of claim i among those so far, each by its first claim, or else the next number.
fn key_among<const L: usize>(claims: &[Claim<L>], first: &[usize], i: usize) -> usize {
    let mut j = 1;
    while j < first.len() && claims[first[j]].key != claims[i].key {
        j += 1;
    }
    j
}

fn divides_six(count: usize) -> bool {
    count >= 2 && 6 % count == 0
}

/// Lays the bits of b behind the h bits of a.
fn behind(mut a: Words, b: &Words, h: usize) -> Words {
    for i in 0..h.div_ceil(64) {
        or_at(&mut a, h + 64 * i, b[i]);
    }
    a
}

/// Returns the first claim of group j. The last groups have one claim more, if the count asks for it.
fn group_at(count: usize, j: usize) -> usize {
    let groups = count.div_ceil(GROUP);
    count / groups * j + j.saturating_sub(groups - count % groups)
}

impl<const L: usize> Extra<'_, L> {
    fn call(
        &self,
        program: usize,
        m: &mut Memory,
        tables: &[u64],
        input: (&[u8], &[u8]),
        out: &mut [u8],
    ) -> bool {
        self.plan.run(self.programs, program, m, tables, input, out)
    }

    fn step(&self, program: usize, m: &mut Memory, tables: &[u64]) {
        self.call(program, m, tables, (&[], &[]), &mut []);
    }

    /// Reads points in the compressed form of SEC 1 (2 or 3, then x), one after the other. Fails, with zeros, unless all
    /// exist and their number is that of points.
    pub fn decompress(
        &self,
        w: &mut Work,
        points: &mut [Point<L>],
        compressed: &[u8],
    ) -> Result<(), Error> {
        let outcome = self
            .plan
            .lift_all(self.programs, &self.of.c, &mut w.p, points, compressed);
        if outcome.is_err() {
            points.fill(Point([[0; L]; 2]));
        }
        outcome
    }

    fn equal_to(&self, m: &mut Memory, point: [Words; 2]) -> Outcome {
        m.set_slot(T0, point[0]);
        m.set_slot(T1, point[1]);
        self.step(EQUAL, m, &[]);
        if is_zero(&m.slot(T2)) {
            Unknown
        } else if is_zero(&m.slot(T3)) {
            Same
        } else {
            Different
        }
    }

    /// As ecdh, with both coordinates.
    pub fn multiply(
        &self,
        w: &mut Work,
        product: &mut Secrets<L, 2>,
        d: &Secret<L>,
        point: &Point<L>,
        seed: &Seed,
    ) -> Result<(), Error> {
        drain();
        let (c, m) = (self.of, self.of.c.memory(&mut w.p));
        if let Err(e) = c.enter(m, point.words(), &seed.0) {
            c.clear(m);
            product.0.as_flattened_mut().fill(0);
            return Err(e);
        }
        c.step(ONCE_COMB, m, &[]); // whatever the method of ecdh
        c.c.field
            .write_once(m, &c.c.shapes[ONCE], &mut w.once, c.made);
        check(self.call(
            MULTIPLY,
            &mut w.p.m,
            &w.once,
            (&d.0, &[]),
            product.0.as_flattened_mut(),
        ))
    }

    /// Eight calls of public_key, which share an inversion. All fail, with zeros, if one does.
    pub fn public_keys8(
        &self,
        w: &mut Work,
        points: &mut [[[u8; L]; 2]; 8],
        d: &Secrets<L, 8>,
    ) -> Result<(), Error> {
        drain();
        let (m, out) = (
            self.of.c.memory(&mut w.p),
            points.as_flattened_mut().as_flattened_mut(),
        );
        check(self.call(
            EIGHT_KEYS,
            m,
            self.of.secret,
            (d.0.as_flattened(), &[]),
            out,
        ))
    }

    /// Eight calls of sign, which share their inversions. All fail, with zeros, if one does. The digests lie in a row and
    /// have one length, of at most 65 bytes.
    pub fn sign8(
        &self,
        w: &mut Work,
        signatures: &mut [[[u8; L]; 2]; 8],
        d: &Secrets<L, 8>,
        k: &Secrets<L, 8>,
        digests: &[u8],
    ) -> Result<(), Error> {
        drain();
        let (out, length, c, p) = (
            signatures.as_flattened_mut().as_flattened_mut(),
            digests.len() / 8,
            &self.of.c,
            &mut w.p,
        );
        if digests.len() != 8 * length || length > 65 {
            out.fill(0);
            return Err(Error);
        }
        c.memory(p);
        c.field.run(
            &eight_digests(&c.field, length),
            &mut p.m,
            &[],
            (digests, &[]),
            &mut [],
        );
        p.m.0[PACE] &= !COLD;
        drain();
        check(self.call(
            EIGHT_SIGNATURES,
            &mut p.m,
            self.of.secret,
            (d.0.as_flattened(), k.0.as_flattened()),
            out,
        ))
    }

    /// Writes the table of ONCE for 2, 3 or 6 points B[j], each with its share of the six teeth: B[j], [2^columns]B[j] and
    /// so on. The start is 2·B[0]. It fails if a point is not on the curve.
    fn bases(&self, w: &mut Work, points: &[Point<L>]) -> Result<(), Error> {
        let c = self.of;
        self.teeth(&mut w.p.m, points, 0)?;
        self.step(BASES, &mut w.p.m, &[]);
        c.c.field
            .write_once(&w.p.m, &c.c.shapes[ONCE], &mut w.once, c.made);
        Ok(())
    }

    /// Keeps the teeth of the points from number j on.
    fn teeth(&self, m: &mut Memory, points: &[Point<L>], j: usize) -> Result<(), Error> {
        if j == points.len() {
            return Ok(());
        }
        self.of.enter(m, points[j].words(), &[0; 32])?;
        self.step(first_share(points.len()) + j, m, &[]);
        self.teeth(m, points, j + 1)
    }

    /// Writes 2, 3 or 6 multiples of a key, the key first, which save doublings in verification. Make them yourself, and
    /// keep them from change like the key: wrong ones let false signatures pass.
    pub fn multiples(
        &self,
        w: &mut Work,
        multiples: &mut [Point<L>],
        point: &Point<L>,
    ) -> Result<(), Error> {
        check(divides_six(multiples.len()))?;
        multiples.fill(Point([[0; L]; 2]));
        self.multiples_from(w, multiples, point, 1)?;
        multiples[0] = *point;
        Ok(())
    }

    fn multiples_from(
        &self,
        w: &mut Work,
        multiples: &mut [Point<L>],
        point: &Point<L>,
        j: usize,
    ) -> Result<(), Error> {
        let (count, mut product) = (multiples.len(), Secrets([[0; L]; 2]));
        if j == count {
            return Ok(());
        }
        let k = Secret(to_bytes(&power(
            j * (6 / count) * columns_once(&self.of.c.field),
        )));
        self.multiply(w, &mut product, &k, point, &Seed::zero())?;
        multiples[j] = Point(product.0);
        self.multiples_from(w, multiples, point, j + 1)
    }

    /// As verify, under the key whose multiples are given.
    pub fn verify_multiples(
        &self,
        w: &mut Work,
        multiples: &[Point<L>],
        digest: &[u8],
        signature: &Signature<L>,
    ) -> Result<(), Error> {
        let c = self.of;
        check(divides_six(multiples.len()))?;
        c.c.memory(&mut w.p);
        self.bases(w, multiples)?;
        let (m, tables) = (&mut w.p.m, &w.once);
        c.scalars(m, digest, signature)?;
        m.set_slot(T1, add(&m.slot(T1), &self.plan.ahead));
        self.step(HALVES, m, tables);
        pick(&c.c.field, m, &c.c.shapes[ALONE], (c.public, c.public));
        self.step(HALVES_SUM, m, tables);
        if is_zero(&m.slot(T3)) {
            return c.verify(w, &multiples[0], digest, signature);
        }
        c.compare(m)
    }

    /// Returns half the scalar of G, the signs for the teeth of A and R, and the number of the scalar that has grown (see
    /// half_size), unless no short pair is found.
    fn short_scalars(&self, k1: &Words, k2: &Words) -> Option<(Words, Words, usize)> {
        let (c, columns) = (self.of, columns_once(&self.of.c.field));
        let (n, h) = (number(&c.c.constants, SLOT * N), 3 * columns);
        let k = plus(k2, k2, &n);
        let (a, v) = shorten(&n, &k, h);
        let size = c.short_pair(&a, &v, &k, h)?;
        let grown = (a[0] & 1) as usize * (1 + (v[0] & 1) as usize);
        let g = plus(
            &c.times_v(k1, &v, &size),
            &[[0; 9], shift_right(add(&n, &power(0)), 1)][grown / 2],
            &n,
        );
        let first = signs(&sub(&a, &power(columns + 1)).0, h); // less what the start comes to
        Some((g, behind(first, &signs(&negate(&v), h), h), grown))
    }

    /// Compares [2·k1]G + [2·k2]A with R, by scalars of half the size. For u ≡ v·2·k2 the two are equal if and only if
    /// [v·2·k1]G + [u]A − [v]R is the point at infinity, since n is prime and 0 < |v| < n. The teeth of A and R take odd
    /// scalars. So 1 is added to u if it is even, else to −v if that is even, else to the scalar of G, and the sum has to
    /// be the point whose scalar has grown. It returns Different too if A or R is not on the curve.
    fn half_size(&self, w: &mut Work, points: &[Point<L>; 2], k1: &Words, k2: &Words) -> Outcome {
        if self.bases(w, points).is_err() {
            return Different;
        }
        let Some((g, both, grown)) = self.short_scalars(k1, k2) else {
            return Unknown;
        };
        let (c, m) = (self.of, &mut w.p.m);
        m.set_slot(T2, g);
        m.set_slot(T1, both);
        self.step(HALVES, m, &w.once);
        pick(&c.c.field, m, &c.c.shapes[ALONE], (c.public, c.public));
        self.step(HALVES_SUM, m, &w.once);
        self.equal_to(
            m,
            [points[0].words(), points[1].words(), generator::<L>()][grown],
        )
    }

    /// The result of verify, by half-size scalars if \[k\]G has an even y-coordinate, and in twice the time if not.
    pub fn verify_even(
        &self,
        w: &mut Work,
        point: &Point<L>,
        digest: &[u8],
        signature: &Signature<L>,
    ) -> Result<(), Error> {
        let (c, mut points, mut even) = (self.of, [*point; 2], [2; 67]);
        let m = c.c.memory(&mut w.p);
        c.scalars(m, digest, signature)?;
        let (k1, k2) = (m.slot(T2), m.slot(T1));
        even[1..L + 1].copy_from_slice(&signature.0[0]);
        if self
            .plan
            .lift_some(self.programs, m, 0, &mut points[1..], &even[..L + 1])
            .is_ok()
            && self.half_size(w, &points, &k1, &k2) == Same
        {
            return Ok(());
        }
        c.verify(w, point, digest, signature)
    }

    /// Fails unless the claim holds.
    pub fn check_claim(&self, w: &mut Work, claim: &Claim<L>) -> Result<(), Error> {
        let c = self.of;
        let m = c.c.memory(&mut w.p);
        let k1 = c.halved(&claim.s, &m.slot(HALF))?;
        let k2 = minus(&[0; 9], &c.halved(&claim.h, &m.slot(HALF))?, &m.slot(N));
        let outcome = self.half_size(w, &[claim.key, claim.r], &k1, &k2);
        if outcome != Unknown {
            return check(outcome == Same);
        }
        // The complete path. Both points are on the curve. For h = 0, G takes the place of A.
        let alone = is_zero(&k2);
        c.comb_of(
            &mut w.p,
            ONCE,
            &mut w.once,
            if alone {
                generator::<L>()
            } else {
                claim.key.words()
            },
            &[0; 32],
            false,
        )?;
        let m = &mut w.p.m;
        m.set_slot(T1, if alone { k1 } else { k2 });
        m.set_slot(T2, if alone { k2 } else { k1 });
        check(!is_zero(&m.slot(T1)))?;
        c.apart(m, &w.once)?;
        check(self.equal_to(m, claim.r.words()) == Same)
    }

    /// Checks [Σ w·s]G − Σ [w·h]A − Σ [w]R = O by a comb with one column for each bit, whose teeth are G, the keys and the
    /// R, seven to a table; each table makes a row. The weights fill the two lowest bands.
    fn group(
        &self,
        p: &mut Program,
        tables: &mut [u64],
        claims: &[Claim<L>],
        random: &[[u8; 16]],
    ) -> Outcome {
        let (c, m) = (self.of, self.of.c.memory(p));
        let kept = &c.c.shapes[PUBLIC];
        if self
            .plan
            .sum(
                self.programs,
                m,
                tables,
                &c.public[kept.at[kept.count]..],
                claims,
                random,
            )
            .is_err()
        {
            return Different;
        }
        if !is_zero(&m.slot(T0)) {
            return Different;
        }
        if is_zero(&m.slot(T1)) {
            return Unknown;
        }
        self.equal_to(m, generator::<L>())
    }

    fn one_by_one(&self, w: &mut Work, claims: &[Claim<L>]) -> Result<(), Error> {
        if claims.len() == 1 {
            return self.check_claim(w, &claims[0]);
        }
        self.one_by_one(w, &claims[..claims.len() / 2])?;
        self.one_by_one(w, &claims[claims.len() / 2..])
    }

    /// Checks the groups from number from to number to, by halves.
    fn groups(
        &self,
        w: &mut Work,
        room: &mut [u64],
        claims: &[Claim<L>],
        random: &[[u8; 16]],
        [from, to]: [usize; 2],
    ) -> Result<(), Error> {
        if to - from > 1 {
            self.groups(w, room, claims, random, [from, from + (to - from) / 2])?;
            return self.groups(w, room, claims, random, [from + (to - from) / 2, to]);
        }
        let (at, end) = (group_at(claims.len(), from), group_at(claims.len(), to));
        let outcome = self.group(&mut w.p, room, &claims[at..end], &random[at..end]);
        if outcome == Unknown {
            return self.one_by_one(w, &claims[at..end]);
        }
        check(outcome == Same)
    }

    /// Fails unless all claims hold. It needs 16 random bytes for each, fresh, independent of those for the others and
    /// unknown to the senders; then a false claim passes with probability 2^−128 at most. room has ROOM_WORDS words for the call.
    pub fn check_claims(
        &self,
        w: &mut Work,
        room: &mut [u64],
        claims: &[Claim<L>],
        random: &[[u8; 16]],
    ) -> Result<(), Error> {
        check(room.len() >= ROOM_WORDS)?;
        check(random.len() == claims.len())?;
        if claims.is_empty() {
            return Ok(());
        }
        self.groups(w, room, claims, random, [0, claims.len().div_ceil(GROUP)])
    }
}

include!("bridge.rs");
