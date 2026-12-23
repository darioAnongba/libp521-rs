# Hashstone public verification with fastp

This experimental `no_std` library verifies public inputs for the
[P-521 Schnorr draft](https://github.com/bitcoin-hashstone/bips/blob/621d3bb8e3ccf8643a1313177a997361cb538d52/bip-p521-schnorr.md#verification).
It uses Anthropic's [fastp](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000002-fast-p521-p384/code/small/rust)
for joint decompression and `Extra::check_claim`, and `tiny-keccak` for the
framed `libp521/v4` SHAKE256 challenge. Its only other dependency is
`crunchy`. The verifier requires no allocator or RustCrypto dependencies.
The original wallet and its signing, HD and MuSig2 implementations are unchanged.
Use only synthetic data. This experiment is unaudited.

## Standalone use

From the root of libp521-rs, supply a checkout of the notes at the revision
below. The driver exports the pinned Rust sources and assembly to a new
directory, joins the split AArch64 file and includes both MIT licenses.
The exported directory is a Cargo package. The source template in
`interop/fastp` needs that export step to populate its `upstream` dependency.

```sh
python3 scripts/compare-fastp.py /path/to/crypto-notes --standalone /path/to/hashstone-fastp
cd /path/to/hashstone-fastp
cargo test --locked --release
cargo tree --locked --edges normal
cargo build --locked --release --lib
```

See `tests/bip.rs` for the initialization sequence. Allocate the curve and
extension storage once and pass a separate mutable `Work` for each concurrent
verification. On the pinned revision, the two reusable tables need 49,087
u64 words (about 384 KiB) plus the workspace. Devices with constrained
memory should budget for these buffers and stack space separately.

Pass a 66-byte packed public key, the original message and a 132-byte
signature to `verify`. In tapscript c2 the message is the 32-byte sighash.
The caller handles the optional sighash byte and validates the hash type.
Only the challenge is reduced modulo the group order. The verifier checks
the point encodings and passes the response unchanged for strict checking.

For repeated keys, `PublicKey::parse` checks the packed bytes once.
`PublicKey::verify` reuses the decoded point and hashes the original bytes,
including parity. No API accepts signing keys.

## Independent signatures

`verify_many(curve, work, items, results)` accepts a slice of `Item` values
and a caller-owned boolean slice of the same length. Each item contains
its own `public`, `message` and `signature` slices. The function writes a
verdict per item in input order and returns true only for a nonempty list
in which every signature passes. A size mismatch clears the entire output
and returns false.

Groups of up to eight share decompression. Each signature has its own
challenge and equation. A decoding error triggers individual verification
of the affected group, preserving the other verdicts. Malformed inputs
can therefore cost more time. This path needs no randomness.

The adapter does not use randomized batch verification. Upstream
`check_claims` accepts an empty list and takes 16 random bytes
per claim. The [draft batch procedure](https://github.com/bitcoin-hashstone/bips/blob/621d3bb8e3ccf8643a1313177a997361cb538d52/bip-p521-schnorr.md#batch-verification)
fixes the first coefficient at one and draws the rest across the full
nonzero scalar range. Upstream proofs do not establish correctness of the
new adapter, its transcript, or Bitcoin consensus integration.

## Watch-only wallet checks

`PublicNode::parse` accepts a 146-byte public draft 4 HD envelope.
Given an authenticated public parent, derive a child at the exact index
with `parent.derive_child(curve, work, index)`. The result is a complete
146-byte public envelope. Parse that envelope to derive another level.
Hardened indices, depth overflow and infinity return `None`. No index is
silently skipped. A zero tweak keeps the point and updates the envelope.

The export adds [one public operation](public_tweak.rs) to its private
copy of fastp. It uses the pinned backend's complete point sum and affine
conversion. The checkout stays untouched. This bridge is variable time,
uses internal APIs and has no upstream proof. Keep it on public data.

Use `parent.verify_child(curve, work, requested_index, &child)` with a
trusted parent and a supplied child. It checks depth, parent fingerprint,
the requested non-hardened index, the full 64-byte chain code and the
child point including parity. The child key can then verify a signature
using `child.key().verify(...)`. The caller authenticates the parent and
chooses the index independently. Only the private wallet can derive a hardened child.

The [wallet reference](https://github.com/Roasbeef/libp521/tree/e364d0ebb30a5dd95b92aaf2c6e1d36c87671b14)
defines the HD bytes. These checks are separate from the Schnorr BIP.

## Verification checks

From the exported package, run the following with Kani 0.68.0 installed.
Use the absolute path to the pinned draft checkout for the reference.
The binary in `examples/` uses std for its text interface.

```sh
cargo kani --lib --no-default-features --output-format terse
cargo test --locked --release --no-default-features
cargo build --locked --release --example verify --no-default-features
python3 -B /path/to/bips/bip-p521-schnorr/differential.py target/release/examples/verify 1 5
cargo build --locked --release --example verify
python3 -B /path/to/bips/bip-p521-schnorr/differential.py target/release/examples/verify 1 5
```

The default feature enables upstream assembly. Kani runs with the portable
backend. Nine harnesses cover packed keys, the signed byte operation,
both whole subtractions, canonical reduction, public HD metadata and
serialization, and transcript framing for HD and 32-byte sighashes. Repeat the Python commands with seeds 2, 3 and 4 in place of 1.
The unmodified driver gave zero mismatches across all four seeds with
five keys per seed on both builds, 520 cases per build. The Rust example checks
the single, cached and grouped APIs against each other for every input.

With Node.js and Python 3 installed, link a standalone consumer and run it
with zero host imports. It checks all 23 draft vectors individually and
together, and verifies the two non-hardened steps of the public HD fixture.

```sh
rustup target add wasm32-unknown-unknown
python3 checks/wasm.py /path/to/bips
```

From libp521-rs, run `scripts/check-reference.sh /path/to/libp521-v4`
with Roasbeef/libp521 at `e364d0ebb30a5dd95b92aaf2c6e1d36c87671b14`.
The Lean model agrees with the pinned verification specification assuming
the backend correctly decodes points and checks the equation, including
the scalar bound. The modeled SHAKE and the correspondence to the Rust
code also remain assumptions. See the libp521-rs proof map in
`lean/README.md` for details.

## Constrained target

The portable build also runs on an emulated Cortex-M4 with 512 KiB each
of flash and SRAM. From the exported package, in a Python environment
with Unicorn 2.1.4 and pyelftools 0.33 installed, run

```sh
rustup target add thumbv7em-none-eabi
python3 -B checks/cortex.py /path/to/bips
```

With Rust 1.99.0 at `-O`, the emulator recorded 9,376,895 instruction
hooks for Schnorr vector 0 including key parsing, and 9,230,566 for HD
child 42 of the parsed public parent at `m/7'`. Initialization is outside
both intervals. A changed message must fail and the full child must
match the fixture. These counts include the checkpoint calls. They
describe one input per operation and do not predict device latency.

The stack touched 478,444 of 524,288 bytes, including initialization,
tables and working memory. The watermark scans RAM prefilled with
`0xa5` and can miss writes of that value. This is a measurement of
this build and path, not a worst-case bound. Firmware, interrupts and
other tasks also need RAM. A physical board was not measured.

## Single verification cost

On an Apple M4 Pro, the adapter was **4.06× faster** than the existing
Rust draft 4 verifier. It was within 1% of the Hashstone C
verifier. Neither reached the 4.02× BIP340 cost implied by 201/50.

| Implementation | Median µs per call | Median paired ratio to BIP340 |
| --- | ---: | ---: |
| libsecp256k1 BIP340 | 15.70 | 1.00× |
| Hashstone PR #7 libsecp521r1 | 82.80 | 5.29× |
| libp521-rs v4 | 336.53 | 21.50× |
| Rust fastp v4 | 82.68 | 5.28× |

The [201-unit charge](https://github.com/bitcoin-hashstone/bips/blob/621d3bb8e3ccf8643a1313177a997361cb538d52/bip-tapscript-c2.md#L338-L349)
reflects how many witness bytes an additional check contributes in the
draft's multisig example. BIP340 costs 50 units. At equal validation
budget, these measurements imply about 32% more verification work for C
and 31% more for fastp. At this BIP340 timing, parity would mean roughly
63.1 µs per P-521 call, about a quarter less time. That estimate assumes
signature checks dominate and the budget is fully used. No block validation
or transaction sighash construction was measured.

Three processes each ran two warmups and 16 recorded rounds with rotating
implementation order. Each measurement covers eight passes over 64 valid
synthetic signatures and 32-byte messages, single-threaded, with keys
parsed from bytes every time. No per-key preparation or batching. Reusable
curve initialization and signing are outside the timer. Both C verifiers
use the same compiler and binary. Times are medians across 48 rounds.
Ratios are medians of within-round quotients. The three fastp run medians
were 5.27×, 5.30× and 5.28× BIP340. Results depend on hardware and compiler.

Measured on macOS 26.6.2 arm64, Apple Clang 21.0.0 with `-O3`, Rust 1.99.0
with Cargo release settings and `rustc -C opt-level=3` for the driver,
fastp default assembly and `Cpu::detect()` flags `0x1019c`. The Rust wallet
baseline is `848db4d8d24c864ba2292ec0fdb5719a2724cb2d`.

## Reproduce the comparison

Use Python 3, Git, tar, a POSIX shell, make, a C compiler and stable Rust.
Use the following local checkouts. The driver checks the relevant source
paths against these commits.

| Repository | Revision |
| --- | --- |
| [anthropics/crypto-notes](https://github.com/anthropics/crypto-notes) | `a9d52cd52f439085d5bcb306a8c318cd258878e9` |
| [bitcoin-hashstone/bitcoin](https://github.com/bitcoin-hashstone/bitcoin/pull/7) | `50004e9dcfe7e6350e0bea4981dc7e67b986c1a2` |
| [bitcoin-hashstone/bips](https://github.com/bitcoin-hashstone/bips/pull/4) | `621d3bb8e3ccf8643a1313177a997361cb538d52` |

Run from the libp521-rs root. The benchmark executable uses the original
RustCrypto-based wallet for the baseline and synthetic P-521 signatures.
It also links both C libraries. These are confined to the comparison.

```sh
python3 scripts/compare-fastp.py /path/to/crypto-notes /path/to/bitcoin /path/to/bips --test
python3 scripts/compare-fastp.py /path/to/crypto-notes /path/to/bitcoin /path/to/bips > rounds.csv
```

Both commands test all three adapter paths on the 23 published Schnorr
vectors and compare 32 public HD children and signatures to the v4 wallet.
The wallet must reject an empty batch and match each result through
its ordinary and singleton paths, including input parsing. All four
verifiers must accept 64 synthetic cases and reject the same cases
after a message change. The second command writes per-round nanoseconds
per call to stdout and summary statistics to stderr.

## Public HD derivation

Run the same comparison with `--children` to measure 100 non-hardened
siblings (indices 0 through 99) of a parsed public parent. Each call
includes the fingerprint and serialization of all 146 bytes. The driver
compares each envelope before timing, alternates order and drops two
warmups before recording 16 rounds. Use `--report` for the single,
grouped and public HD measurements on one build. Each measurement emits
a separate CSV table. Timings are informational.

## Where the time goes

Run the separate profile from the libp521-rs root.

```sh
python3 scripts/compare-fastp.py /path/to/crypto-notes /path/to/bitcoin /path/to/bips --stages > stages.csv
```

The M4 Pro profile below uses the same 64 synthetic signatures as the
single-call comparison. Each of three fresh processes excluded two
warmups and recorded 21 rounds in rotating order. Figures are medians
over those 63 rounds. Each ratio uses the BIP340 time within its round.

| Raw key and signature bytes | µs per signature | Relative to BIP340 |
| --- | ---: | ---: |
| BIP340 | 15.65 | 1.00× |
| P-521, one at a time | 82.89 | 5.31× |
| P-521, eight pairs of points decompressed together | 69.57 | 4.46× |

The public `verify_many` API sends 16 points to one `decompress` call,
then computes eight v4 challenges and checks eight separate equations.
It saves 16.0% of the time per signature for these full groups of valid
inputs. It never calls `check_claims` or combines equations. Tests change
each message and set reserved bits in each key and commitment in turn.

Timed in isolation, decompression of a key and commitment took 22.60 µs
per signature, falling to 9.25 µs with eight pairs. The SHAKE256
challenge took 0.42 µs and the equation check took 59.72 µs. These
measurements start with the inputs for each stage already prepared.
They exclude the other stages and should not be added to the end-to-end
measurements.

The script interpreter may need one signature result before it can
determine the next check. Scheduling, incomplete groups, invalid input
handling, cache effects and CPU differences all matter. These timings
give no basis to change the consensus charge.
