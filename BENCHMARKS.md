# Wallet benchmarks

## Rust and C on draft 4

We compared [libp521-rs at 84a36ca](https://github.com/darioAnongba/libp521-rs/tree/84a36ca)
with [rbitcoin-org/libsecp521r1 at 97dcedb](https://github.com/rbitcoin-org/libsecp521r1/tree/97dcedb26a5000517dc387377a9b2e845e0317d5/p521).
Both implement the packed 66-byte key and 132-byte Schnorr signature
format in draft 4. The C pin targets that draft. The Rust crate also
exposes separate draft 5 and 6 APIs. The C library offers a broader set
of curve operations, including ECDSA and ECDH.

| Operation | Rust µs | C µs | Rust / C |
| --- | ---: | ---: | ---: |
| adaptor/pre-sign | 455.26 | 112.65 | 4.04× |
| hd/node-hardened-private | 75.49 | 34.65 | 2.18× |
| hd/node-normal-private | 75.38 | 34.66 | 2.17× |
| hd/node-normal-public | 76.27 | 91.68 | 0.83× |
| musig2/two-party-round | 3238.65 | 1229.12 | 2.63× |
| schnorr/sign+self-verify | 463.40 | 108.34 | 4.28× |
| schnorr/verify | 312.18 | 71.74 | 4.35× |

C took less time on six of seven workloads, including Schnorr verification
(71.74 µs against 312.18 µs) and the two-party MuSig2 round (1.23 ms
against 3.24 ms). Rust used about 17% less time for public HD derivation.

Times are medians in microseconds per operation. A ratio above 1 means
Rust took longer. The host was an Apple M4 Pro running macOS 26.6.2
on arm64. Rust used rustc 1.99.0, the default Cargo bench profile and
RustCrypto p521 0.14.1. C used Apple Clang 21.0.0 with the library's
default `-O2` and window size 13. These are warm API calls on one host.
Elapsed time alone says nothing about timing safety.

### What the calls include

The [Rust driver](interop/c/bench.rs) and [C fixture](interop/c/wallet.c)
start with a synthetic 32-byte seed filled with 42, a 32-byte message
filled with 7 and zero auxiliary bytes. Before timing, the driver checks
that both sides produce identical Schnorr signatures, adaptor pre-signatures
and all three child envelopes. Each side verifies the other's single and
two-party signatures and rejects a changed response.

- **Signing and verification** use the same prebuilt key objects throughout.
  C stores the public key in the keypair. Rust computes it inside signing.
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

Follow the [checkout instructions](CONTRIBUTING.md#c-interoperability-and-benchmarks)
and run `scripts/compare-c.py ../libsecp521r1`. Each pass uses one Criterion
binary with the C library linked only for this benchmark. The second pass
reverses the order within each pair. Each implementation gets a one-second
warmup and 30 samples with a three-second measurement target per pass.
The script divides each sample's duration by its iteration count, takes
the median of all 60 samples and computes ratios before rounding. CI uses
`--test` for correctness without timing thresholds.

## Rust and Go on draft 4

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
