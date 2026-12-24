# Hashstone P-521 wallet protocols with fastp

This experimental `no_std` library signs and verifies messages for the
[P-521 Schnorr draft](https://github.com/bitcoin-hashstone/bips/blob/621d3bb8e3ccf8643a1313177a997361cb538d52/bip-p521-schnorr.md#verification).
It uses Anthropic's [fastp](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000002-fast-p521-p384/code/small/rust)
for joint decompression and `Extra::check_claim`, and `tiny-keccak` for the
framed `libp521/v4` SHAKE256 challenge. The other dependencies are `crunchy`
and `rand_core` for the RNG traits. The adapter requires no allocator
or RustCrypto dependencies. The std wallet uses the same pinned curve code.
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
operation. On the pinned revision, the two reusable tables need 49,087
u64 words (about 384 KiB) plus the workspace. Devices with constrained
memory should budget for these buffers and stack space separately.

Pass a 66-byte packed public key, the original message and a 132-byte
signature to `verify`. In tapscript c2 the message is the 32-byte sighash.
The caller handles the optional sighash byte and validates the hash type.
Only the challenge is reduced modulo the group order. The verifier checks
the point encodings and passes the response unchanged for strict checking.

For repeated keys, `PublicKey::parse` checks the packed bytes once.
`PublicKey::verify` reuses the decoded point and hashes the original bytes,
including parity.

## Signing and private derivation

`SigningKey::from_bytes` requires a canonical, nonzero 66-byte scalar.
Supply the curve extension, workspace, original message and 32 fresh
auxiliary bytes to `sign`. The v4 mask covers all 66 key bytes. The
signer uses the secret fixed-base path for the key, nonce and response.
It recomputes the challenge from the two packed encodings and checks
`sG = R + eP` before returning 132 bytes. Only the public side uses a
variable-time point sum. An infinite sum requires a zero response.
The signer returns `None` on zero nonce or failed self-check.

`PrivateNode::master` takes 32 to 64 seed bytes. `child` uses the exact
u32 index, including the hardened bit. Depth overflow and zero keys
fail without retry. `to_public` preserves the chain and origin in the
watch-only format. `to_private` returns a plaintext `Secret<146>` for
`from_private`. Keep this envelope private. A public parent plus a
non-hardened child secret exposes the parent secret.

The export also includes a local bridge from `private_scalar.rs`.
It calls fastp's secret multiplication, scalar addition and Montgomery
product, and builds the public half of the self-check from the pinned
point operations. The backend's upstream proofs do not cover this bridge.
Selected buffers are wiped on drop. Moves, caller buffers, intermediate
points, compiler temporaries and SHAKE state can retain copies. No
end-to-end timing or erasure guarantee is implied.

## MuSig2

Use `musig2::Roster::<N>::new` for an agreed order or `sorted` for
lexicographic order. Authenticate the distinct packed keys, tweaks,
final aggregate key and message independently. Use `with_tweaks` before
starting a session. Order all nonce pairs and shares by `signing_keys()`.
Choose N at compile time. Storage scales linearly with N and duplicate
checks take quadratic time. Budget for the roster and round on the stack.

* Call `start` with a 32-byte message when the roster and message are known.
* Call `preprocess` with a known roster and `bind` the message later.
* Before the roster is known, use `Reservation::new`, then `claim` the
  roster and `bind` one message.

Supply a cryptographic RNG implementing `rand_core::TryCryptoRng`. Each
attempt needs 32 fresh secret bytes and fails if the RNG fails. The
package supplies no entropy source. Never fork or restore a snapshot
with live nonces or duplicate the RNG state. The deterministic fixture
in `checks/` is only for synthetic tests.

Exchange 132-byte public nonce pairs. `Session::sign` consumes the session
even on failure. It checks the signer's own pair and verifies its 66-byte
share before release. `verify_share` checks an individual share. `combine`
checks every share, applies the cumulative tweak once and verifies the
final 132-byte signature. See `tests/protocols.rs` for worked exchanges.

## Adaptor signatures

Use a dedicated `adaptor::AdaptorSecret`. Anyone who sees a pre-signature
and its completion can recover this secret. Give the signer only its
packed point. `SigningKey::pre_sign` accepts the parsed point, original
message and 32 fresh auxiliary bytes and checks the pre-signature before
release. The wire format is the 66-byte packed commitment followed by
a 66-byte canonical response. Keep the commitment parity.

Use `PreSignature::parse` for the encoding and `verify` to authenticate
it against the intended key, message and adaptor point. Both `adapt` and
`extract` check the pre-signature, the completed signature and the secret
against the point. Extraction also requires the identical commitment.
These wallet protocols follow the pinned v4 reference. Only the completed
Schnorr signatures go to the draft verifier.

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

The export adds a public tweak operation from `public_tweak.rs` to its private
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
backend. Twenty-one harnesses cover packed keys, the signed byte operation,
both whole subtractions, canonical reduction, public HD metadata and
serialization, strict private scalar and origin checks, the masked final
subtraction, auxiliary XOR and transcript framing for HD and 32-byte
messages. This includes the adaptor nonce, roster and nonce layouts,
commitment parity, duplicate keys and local nonce indexing at fixed
sizes. Repeat the Python commands with seeds 2, 3 and 4 in place of 1.
The unmodified driver gave zero mismatches across all four seeds with
five keys per seed on both builds, 520 cases per build. The Rust example checks
the single, cached and grouped APIs against each other for every input.

With Node.js and Python 3 installed, link a standalone consumer and run it
with zero host imports. It checks all 23 draft vectors individually and
together, reproduces the five signing vectors, and checks private and
public derivation against the four-node HD fixture. It also runs a
two-party MuSig2 round and an adaptor exchange against pinned outputs.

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

On Linux, from libp521-rs, run `scripts/check-fastp-ct.sh /path/to/hashstone-fastp`
with Valgrind, its headers and a C compiler. The test instruments a copy of
the portable release build. It marks synthetic keys, seeds, auxiliary
inputs, MuSig2 entropy and adaptor secrets undefined. It checks two
intentional violations and inspects shadow bits on private envelopes,
shares and responses. Public keys, commitments and final validity bits are marked defined. This checks specific executions.

## Constrained target

The portable build also runs on an emulated Cortex-M4 with 512 KiB each
of flash and SRAM. From the exported package, in a Python environment
with Unicorn 2.1.4 and pyelftools 0.33 installed, run

```sh
rustup target add thumbv7em-none-eabi
python3 -B checks/cortex.py /path/to/bips
```

With Rust 1.99.0 at `-O`, the emulator recorded the following instruction
hooks. The checks include draft vector 0, the pinned HD fixture
`m/7'/42`, an adaptor exchange and a two-party session with fixture
entropy. Initialization and roster setup are outside the intervals.
Counts include the checkpoint calls and do not predict hardware latency.

| Operation | Instruction hooks |
| --- | ---: |
| Verify from bytes | 9,376,935 |
| Derive public child 42 | 9,230,661 |
| Sign with self-check | 15,438,140 |
| Derive hardened private child | 2,030,630 |
| Derive normal private child | 2,030,620 |
| Pre-sign with self-check | 16,954,308 |
| Complete with checks | 24,927,036 |
| Two-party MuSig2 round | 128,256,934 |

The stack touched 498,736 of 524,288 bytes, including initialization,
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

Run from the libp521-rs root. The benchmark executable uses the frozen
[RustCrypto wallet](../rustcrypto) for the baseline and synthetic P-521 signatures.
It also links both C libraries. These are confined to the comparison.

```sh
python3 scripts/compare-fastp.py /path/to/crypto-notes /path/to/bitcoin /path/to/bips --test
python3 scripts/compare-fastp.py /path/to/crypto-notes /path/to/bitcoin /path/to/bips > rounds.csv
```

Both commands test all three adapter paths on the 23 published Schnorr
vectors and compare 32 public HD children and signatures to the v4 wallet.
All five rows with secret material must reproduce the published signatures.
`--test`, `--private` and `--report` also compare 224 complete private and
public envelopes and associated signatures across 32 synthetic roots,
including the largest hardened and normal indices.
`--test`, `--protocols` and `--report` mix one RustCrypto signer with one
fastp signer in 32 MuSig2 rounds. The wallets check each other's shares
and produce identical signatures. The same runs compare 32 adaptor
exchanges across message lengths from zero to 1,024 bytes.
The wallet must reject an empty batch and match each result through
its ordinary and singleton paths, including input parsing. All four
verifiers must accept 64 synthetic cases and reject the same cases
after a message change. The second command writes per-round nanoseconds
per call to stdout and summary statistics to stderr.

## Signing and private HD benchmarks

Run the comparison with `--private` to reproduce these measurements.
The baseline is the unchanged draft 4 RustCrypto wallet at `288c85a`.
Both sides include signature self-verification. Cold signing imports
the scalar, while the reuse case holds a previously used signer. Only
the RustCrypto signer caches its public key. Each cold HD measurement
imports the same private envelope and exports all 146 bytes of the final
private node. Each level computes a parent fingerprint, including hardened
steps. Seed expansion and reusable curve initialization are excluded.

| Apple M4 Pro, per operation | RustCrypto | fastp | Paired speedup |
| --- | ---: | ---: | ---: |
| Sign, fresh key | 456.60 µs | 101.44 µs | 4.50× |
| Sign, reused key | 359.74 µs | 103.87 µs | 3.47× |
| Normal private child 42 | 76.32 µs | 10.17 µs | 7.53× |
| Hardened private child 42' | 76.24 µs | 10.04 µs | 7.63× |
| Private path `m/84'/0'/0'/0/42` | 380.53 µs | 53.11 µs | 7.20× |

Three fresh processes ran 32 synthetic keys per operation per round,
alternating which implementation ran first. After two warmups per
process, the table reports medians over 48 rounds. Speedups are medians
of within-round ratios. The signing workload uses 32-byte messages and
32-byte auxiliary inputs. macOS 26.6.2 arm64, Rust 1.99.0 release builds,
driver at `-C opt-level=3`, default assembly, CPU flags `0x1019c`.
These wallet measurements do not change the verification cost above.

## MuSig2 and adaptor benchmarks

Run the comparison with `--protocols` for these Apple M4 Pro measurements.
The baseline is the unchanged RustCrypto wallet at `d76b76c`.

| Operation | RustCrypto | fastp | Paired speedup |
| --- | ---: | ---: | ---: |
| Two-key roster | 280.59 µs | 83.20 µs | 3.38× |
| Two-party MuSig2 round | 3,175.10 µs | 993.98 µs | 3.20× |
| Adaptor pre-sign | 393.89 µs | 138.86 µs | 2.83× |
| Verify pre-signature | 312.45 µs | 92.79 µs | 3.38× |
| Complete signature | 702.26 µs | 195.01 µs | 3.58× |
| Extract secret | 711.46 µs | 186.91 µs | 3.81× |

Both roster timings start with packed public keys. A round reuses an
untweaked roster and two signing keys. It includes fresh OS randomness,
two message-bound nonce pairs, two self-checked shares, combination with
both share checks and final verification. It excludes transport and
roster creation. The RustCrypto signers reuse cached public keys.

Pre-signing includes its self-check. Both wallets reuse parsed public keys,
adaptor points and pre-signatures for subsequent operations. Completion
and extraction each check both equations and the adaptor point. All
messages are 32 bytes. The adaptor cases use synthetic auxiliary inputs.

Three fresh processes each ran two warmups and 16 recorded rounds,
alternating order and timing 16 calls per operation per wallet. The table
shows medians across 48 rounds and medians of the paired ratios.
macOS 26.6.2 arm64, Rust 1.99.0 release builds, driver at
`-C opt-level=3`, default assembly, CPU flags `0x1019c`. These timings
measure wallet work and say nothing about block validation cost.

## Public HD derivation

Run the same comparison with `--children` to measure 100 non-hardened
siblings (indices 0 through 99) of a parsed public parent. Each call
includes the fingerprint and serialization of all 146 bytes. The driver
compares each envelope before timing, alternates order and drops two
warmups before recording 16 rounds. Use `--report` for the single,
grouped, public HD, private wallet and protocol measurements on one build.
Each measurement emits a separate CSV table. Timings are informational.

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
