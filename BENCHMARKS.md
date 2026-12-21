# Wallet benchmarks

## Go, C and Rust on draft 4

Each table measures all three implementations on one machine. Entries are
median **microseconds per call**. Lower is faster. A dash means the API
has no equivalent or the prepared table does not apply. Batch timing is
for eight signatures and MuSig2 timing is for a complete two-party round.

- [Go · Roasbeef/libp521](https://github.com/Roasbeef/libp521/tree/e364d0ebb30a5dd95b92aaf2c6e1d36c87671b14)
  at the draft 4 interoperability pin.
- [C · rbitcoin-org/libsecp521r1](https://github.com/rbitcoin-org/libsecp521r1/tree/97dcedb26a5000517dc387377a9b2e845e0317d5/p521)
  at the same C pin as the earlier comparison.
- [Rust · libp521-rs](https://github.com/darioAnongba/libp521-rs/tree/b1b86d89e73af3b1413f7a3cff25cc43153b343d)
  with ordinary keys and with `prepare_verifier()` called before timing.

Both machines gave the same ranking for each workload. **C** was
fastest for Schnorr, adaptor pre-signing and MuSig2. **Go** was fastest
for hardened private derivation. **Rust** was fastest for normal private
and public derivation and for the two-library batch comparison.

For repeated Schnorr verification, prepared Rust took about half as long
as ordinary Rust. Go took 3.09× as long as prepared Rust on Linux and
4.03× as long on macOS. Prepared Rust took 1.95× and 1.91× as long as C,
respectively.

### Linux x86-64

[GitHub runner and logs](https://github.com/darioAnongba/libp521-rs/actions/runs/50803770815) · AMD EPYC 9V74 · Ubuntu 24.04 · Go 1.26.11 · GCC 13.3.0 · rustc 1.100.1

| Operation | Go µs | C µs | Rust µs | Prepared Rust µs |
| --- | ---: | ---: | ---: | ---: |
| schnorr/sign+self-verify | 1465.17 | **280.30** | 953.91 | 528.96 |
| schnorr/verify | 1088.36 | **180.43** | 772.28 | 352.26 |
| adaptor/pre-sign | 1561.99 | **288.80** | 934.65 | 507.26 |
| musig2/two-party-round | 13377.99 | **3120.07** | 7384.66 | 6959.61 |
| batch/verify-8 | 6524.06 | — | **2183.44** | — |
| hd/node-normal-private | 208.12 | 95.80 | **2.86** | — |
| hd/node-hardened-private | **2.13** | 95.86 | 2.74 | — |
| hd/node-normal-public | 292.02 | 231.46 | **176.55** | — |

### macOS arm64

Apple M4 Pro · macOS 26.6.2 · Go 1.26.1 · Apple Clang 21.0.0 · rustc 1.99.0

| Operation | Go µs | C µs | Rust µs | Prepared Rust µs |
| --- | ---: | ---: | ---: | ---: |
| schnorr/sign+self-verify | 817.63 | **112.47** | 402.97 | 230.01 |
| schnorr/verify | 602.47 | **78.25** | 323.88 | 149.63 |
| adaptor/pre-sign | 864.23 | **115.97** | 394.46 | 220.13 |
| musig2/two-party-round | 7433.93 | **1272.76** | 3214.98 | 2988.34 |
| batch/verify-8 | 3688.89 | — | **888.98** | — |
| hd/node-normal-private | 115.67 | 35.83 | **1.64** | — |
| hd/node-hardened-private | **0.98** | 35.89 | 1.56 | — |
| hd/node-normal-public | 155.23 | 94.59 | **78.75** | — |

### How to read the comparison

The drivers use a synthetic 32-byte seed filled with 42, a 32-byte
message filled with 7 and 32 zero bytes of auxiliary input. The batch
uses eight distinct messages under the same key. Setup and process
startup are outside the timer. These are warm API measurements.

- **Signing** includes self-verification and serialization. Each verifier
  starts with a public key object and 132 signature bytes. The Go signer
  derives its public key on each call. Rust caches it on first use and C
  starts with a keypair. Prepared Rust also stores a table of public
  multiples. On the Linux runner, preparing a draft 4 verifier took
  553.64 µs. Two verifications under the same key covered that setup cost.
- **HD** uses the same parent repeatedly. Each call derives a child at
  index 42, with the hardened bit where indicated, computes the parent
  fingerprint and returns a 146-byte envelope. The Go pin exposes
  `ExtendedKey.Derive` and has no envelope exporter. Our [benchmark
  adapter](interop/wallet_test.go) uses the pinned `hd/id` function and
  the layout from [Go's transcript test](https://github.com/Roasbeef/libp521/blob/e364d0ebb30a5dd95b92aaf2c6e1d36c87671b14/bip32/extendedkey_test.go#L102-L200).
  It reuses the packed parent for the fingerprint. Go's normal private
  derivation still computes the public point internally. These timings
  apply to siblings. A chain of fresh parents has different costs.
- **MuSig2** includes fresh randomness, both signers, exchanged nonce
  pairs, checked shares and a verified final signature. The roster is
  built once. Go combines in one signer's session. Rust and C use a
  separate combiner. Rust preparation affects the final check only.
- **Batch verification** includes parsing eight signatures and drawing
  fresh weights in Go and Rust. The C pin has no matching batch API.

### Reproduce the three-way run

Follow [the checkout instructions](CONTRIBUTING.md#c-interoperability-and-benchmarks),
then run `scripts/compare-c.py ../libsecp521r1 --go ../libp521-v4` or
dispatch [Wallet benchmarks](.github/workflows/benchmarks.yml) without a
baseline. Before timing, the drivers compare the Schnorr signature,
adaptor pre-signature and three HD envelopes byte for byte across all
three implementations. Rust and C also verify Go's randomized MuSig2
signature. CI runs these checks and exercises each call without timing
thresholds.

The [Go harness](interop/bench_test.go) uses one logical processor and
three one-second measurements per operation before the paired Rust and
C runs and three after. The Go column takes the median of all six measurements.
The [Rust and C harness](interop/c/bench.rs) uses two Criterion passes
with the order reversed. Each pass warms up for one second and targets
three seconds for 30 samples per operation. The reported median uses all
60 per-iteration times. Builds use the Go defaults, Cargo's bench profile
and C `-O2` with window size 13. Small differences can reflect harness
and host variability.


## Rust and C on draft 4

This earlier run isolates the effect of the Rust optimizations. Its timings
come from a different CPU than either three-way table above.

We ran [libp521-rs at 4d67e43](https://github.com/darioAnongba/libp521-rs/tree/4d67e43)
beside [Rearden's libsecp521r1 at 97dcedb](https://github.com/rbitcoin-org/libsecp521r1/tree/97dcedb26a5000517dc387377a9b2e845e0317d5/p521).
Both use the packed 66-byte key and 132-byte signature. We also reran
[the previous Rust version](https://github.com/darioAnongba/libp521-rs/tree/6dafa63)
on the same runner. Times are microseconds per call. Lower is better.

| Operation | Rust before | Rust now | Rust prepared | C |
| --- | ---: | ---: | ---: | ---: |
| adaptor/pre-sign | 1210.92 | 1027.07 | 562.91 | 297.28 |
| hd/node-hardened-private | 188.98 | 2.85 | — | 105.51 |
| hd/node-normal-private | 189.00 | 2.93 | — | 105.52 |
| hd/node-normal-public | 190.56 | 190.93 | — | 227.11 |
| musig2/two-party-round | 8509.07 | 8156.89 | 7668.33 | 3112.20 |
| schnorr/sign+self-verify | 1233.29 | 1047.25 | 576.62 | 288.49 |
| schnorr/verify | 859.59 | 856.25 | 383.21 | 177.96 |

The ordinary Rust column reuses key objects. The prepared column also
calls `prepare_verifier()` once outside the timer, on the signing key
or aggregate roster. HD derivation does not use this table.

With a prepared draft 4 key, signing and verification took 53% and 55%
less time than in the previous Rust version. They still took 2.00× and
2.15× as long as C. Without preparation, reusing the key saved 15% on
signing and made little difference to verification. Preparing a roster
and reusing the signers saved about 10% on a full MuSig2 round.

The C column comes from the run beside the new Rust version. All seven
C medians were within 0.1% of their respective baseline run values.
For the earlier Apple M4 Pro comparison see the
[historical results](https://github.com/darioAnongba/libp521-rs/blob/6dafa63/BENCHMARKS.md).
Keep the two machines' absolute timings separate.

### Where the time goes

- **Schnorr verification** checks `sG = R + eP`. The [RustCrypto variable-base
  product](https://docs.rs/primeorder/0.14.0/src/primeorder/projective.rs.html)
  for `eP` took 632.97 µs in isolation, versus 158.62 µs for
  the generator product and 28.56 µs to decode a point. These separate
  measurements use synthetic scalars and do not sum exactly to the wallet
  call. The direct draft 4 path still does both products.
- **The C verifier** uses [Antipa half-GCD](https://github.com/rbitcoin-org/libsecp521r1/blob/97dcedb26a5000517dc387377a9b2e845e0317d5/p521/src/p521_impl.h#L924-L960)
  and a [joint multiplication](https://github.com/rbitcoin-org/libsecp521r1/blob/97dcedb26a5000517dc387377a9b2e845e0317d5/p521/src/ecmult_impl.h#L399-L450).
  Its fast path shares up to 262 doubling steps across the terms. It also
  uses mixed additions and tables for two halves of the generator scalar.
  The [C signer](https://github.com/rbitcoin-org/libsecp521r1/blob/97dcedb26a5000517dc387377a9b2e845e0317d5/p521/src/modules/schnorrsig/main_impl.h#L65-L84)
  marks the candidate signature public before this check. Rust keeps the
  response marked private through verification in its [secret-flow
  tests](SECURITY.md#secret-dependent-control-flow).
- **The prepared Rust verifier** stores multiples of a single public key.
  Its [draft 4 schedule](src/verifier.rs) processes 19 rows in seven columns,
  with 24 doublings per challenge after setup. It scans every row slot
  even for a zero digit. The same code uses 13 rows and five columns in
  drafts 5 and 6. Each response still uses RustCrypto's full-width
  generator table. No signing check is skipped.
- **Signing and HD** previously recomputed the signer's public key for
  every call. Rust now keeps the point from first use. C signing starts
  with a keypair while [C private derivation](https://github.com/rbitcoin-org/libsecp521r1/blob/97dcedb26a5000517dc387377a9b2e845e0317d5/p521/src/modules/hd/main_impl.h#L156-L189)
  computes the parent point for each fingerprint. A fresh Rust node took
  189.36 µs for the first normal private child. A fresh signer took
  1239.36 µs to sign and check. The repeated-parent speedup applies
  to siblings. A path through distinct parents pays the first-use cost
  at each level.
- **MuSig2** benefits less. Each signer still processes fresh nonce pairs
  and verifies a share. The combiner rechecks both shares. Only the final
  signature check uses the prepared aggregate table.

### Cost of preparing a verifier

| Draft | Prepare once | Verify directly | Verify prepared |
| --- | ---: | ---: | ---: |
| v4 | 617.08 | 861.82 | 387.14 |
| v5 | 324.36 | 529.42 | 295.59 |
| v6 | 324.47 | 526.17 | 293.49 |

The table payload is about 32 KiB per prepared draft 4 key and 22 KiB
for either short draft on this host. At these medians, the second
verification under the same key pays for preparation in every draft.
For example, two direct draft 4 checks cost 1,723.64 µs, versus
617.08 + 2 × 387.14 = 1,391.36 µs with preparation.

For drafts 5 and 6, even direct verification processes only 65 signed
digits for the 256-bit challenge, including its carry. The C pin only
implements draft 4.

### Measurement conditions

The [benchmark run](https://github.com/darioAnongba/libp521-rs/actions/runs/50797997643)
used one Ubuntu 24.04 x86-64 runner with an Intel Xeon Platinum 8370C at 2.80 GHz. Rust used
rustc 1.100.1, the default Cargo bench profile and RustCrypto p521 0.14.1.
C used GCC 13.3.0 with the library's default `-O2` and window size 13.
All measurements use warm generator tables. These results describe
wallet API calls on one host. They do not establish timing safety.

### What the calls include

The [Rust driver](interop/c/bench.rs) and [C fixture](interop/c/wallet.c)
start with a synthetic 32-byte seed filled with 42, a 32-byte message
filled with 7 and zero auxiliary bytes. Before timing, the driver checks
that both sides produce identical Schnorr signatures, adaptor pre-signatures
and all three child envelopes. Each side verifies the other's single and
two-party signatures and rejects a changed response.

- **Signing and verification** use the same prebuilt key objects throughout.
  C stores the public key in the keypair. Rust keeps it after first use.
  Both verify before returning a signature or pre-signature. Verification
  starts with a parsed public key and 132 signature bytes.
- **HD derivation** includes parent metadata and serialization of the
  146-byte child at index 42 or 42 hardened. Rust uses `Node`. The Go
  comparison below uses `Extended`, which omits the parent fingerprint
  and envelope, so the two HD tables measure different work.
- **MuSig2** starts with a prepared roster for the root and child 1. Each
  signer draws fresh OS randomness and checks its own share. The signers
  and combiner independently process both serialized nonce pairs. The
  combiner verifies both shares and the final signature. All communication
  stays in memory.

The pinned C headers expose no matching batch-verification API, so the
comparison omits that workload.

### Reproduce the C comparison

Run [Wallet benchmarks](.github/workflows/benchmarks.yml) with baseline
`6dafa633ee2443c32ba4ad507c29d915f7c1527f` to compare revisions on one runner.
The current workflow also includes Go for the newer revision.
For a local Rust and C run, follow the [checkout instructions](CONTRIBUTING.md#c-interoperability-and-benchmarks)
and run `scripts/compare-c.py ../libsecp521r1`. Each pass uses one Criterion
binary with the C library linked only for this benchmark. The second pass
reverses the Rust and C positions, keeping prepared Rust in the middle
where available. Each implementation gets a one-second
warmup and 30 samples with a three-second measurement target per pass.
The script divides each sample's duration by its iteration count, takes
the median of all 60 samples and computes ratios before rounding. The
earlier run used the same protocol with only the two original columns.
CI uses `--test` for correctness without timing thresholds.

For the separate [component measurements](benches/verification.rs), run
the `verification` command in [Contributing](CONTRIBUTING.md#local-checks).
These are medians of 30 samples in a single pass. The first-use cases
exclude master seed expansion and use a fresh node for each iteration.
The preparation case starts with an already derived public key.

## Historical Rust and Go comparison on draft 4

This historical table uses a different Go pin and bare HD derivation.
Use the [three-way comparison](#go-c-and-rust-on-draft-4) for current numbers.

One local comparison on an Apple M4 Pro (macOS, arm64) with rustc 1.99.0,
RustCrypto p521 0.14.1 and Go 1.26.1, using the [same draft 4 profile](https://github.com/Roasbeef/libp521/tree/848ce8e45789d1e3e310203b5d0944752354abce).
Both builds used their standard optimized settings without extra compiler
flags. Lower elapsed time is better. A ratio below 1 means Rust took less
time for that workload.

| Operation | Rust µs | Go µs | Rust / Go |
| --- | ---: | ---: | ---: |
| adaptor/pre-sign | 431.93 | 829.91 | 0.52× |
| batch/verify-8 | 813.17 | 3570.54 | 0.23× |
| hd/hardened-private | 0.97 | 0.62 | 1.56× |
| hd/normal-private | 71.97 | 112.21 | 0.64× |
| musig2/two-party-round | 3066.93 | 7180.59 | 0.43× |
| schnorr/sign+self-verify | 440.03 | 792.64 | 0.56× |
| schnorr/verify | 297.75 | 586.62 | 0.51× |

The largest difference here was the eight-signature batch. The Rust API
uses RustCrypto's variable-time multiscalar multiplication, and the Go API
parses signatures into objects before calling the batch verifier. This
measures the complete calls shown below. It does not isolate the cost of
any one curve operation or predict performance on other hosts.

### Effect of the Rust changes

The same harness on the same machine compared the hardened baseline
[`cf0fbfd`](https://github.com/darioAnongba/libp521-rs/commit/cf0fbfd)
with [`26ddc4a`](https://github.com/darioAnongba/libp521-rs/commit/26ddc4a).
The second build enables RustCrypto's precomputed generator table,
shares doublings during MuSig2 share verification and skips multiplication
by the known unit weight. Both builds verify signatures before release.

| Operation | Before µs | After µs | Elapsed time saved |
| --- | ---: | ---: | ---: |
| adaptor/pre-sign | 974.08 | 431.93 | 55.7% |
| batch/verify-8 | 837.23 | 813.17 | 2.9% |
| hd/hardened-private | 0.97 | 0.97 | 0.0% |
| hd/normal-private | 241.65 | 71.97 | 70.2% |
| musig2/two-party-round | 5853.10 | 3066.93 | 47.6% |
| schnorr/sign+self-verify | 971.27 | 440.03 | 54.7% |
| schnorr/verify | 470.30 | 297.75 | 36.7% |

The generator table trades memory and one-time initialization for faster
repeated calls. These are warm measurements. They exclude startup latency.
The public batch and hardened derivation paths use neither of the new
multiplication strategies. Treat their small differences as noise.

### Workloads

The [Rust harness](benches/protocols.rs) and [Go harness](interop/bench_test.go)
use the same synthetic 32-byte seed, message bytes, keys and derivation
indices. Setup happens outside each measurement.

- Signing includes self-verification. Pre-signing includes the adaptor
  equation check. Both use all-zero auxiliary test data.
- Verification begins with a public key object and raw signature bytes.
  Go calls `ParseSignature` inside the timed loop. Rust takes the bytes
  directly. The batch uses eight distinct messages under one key and
  fresh random coefficients. Times are per batch.
- Each derivation starts at the same private root and returns a private
  child at index 42 with or without the hardened bit.
- MuSig2 uses two prebuilt signer contexts in Go and a shared roster in
  Rust. Times include fresh randomness, both signers, local nonce exchange,
  both shares and one verified combination. There is no network transport.

### Reproduce the Go comparison

With the pinned checkout from [CONTRIBUTING.md](CONTRIBUTING.md), run

```sh
scripts/compare.py /path/to/libp521
```

The script runs the implementations sequentially and prints a Markdown
table. The Rust column uses Criterion's median estimate from 30 samples
with one second of warmup and a three-second measurement target. The Go
column uses the median of five one-second benchmark runs with one logical
processor. Ratios use unrounded values. The harnesses have different
sampling methods. Treat small differences cautiously. CI exercises each
workload once without a timing threshold.
