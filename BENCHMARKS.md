# Wallet benchmarks

One local comparison on an Apple M4 Pro (macOS, arm64) with rustc 1.99.0,
RustCrypto p521 0.14.1 and Go 1.26.1, using the [same draft 4 profile](https://github.com/Roasbeef/libp521/tree/848ce8e45789d1e3e310203b5d0944752354abce).
Both builds used their standard optimized settings without extra compiler
flags. Lower elapsed time is better. A ratio below 1 means Rust took less
time for that workload.

| Operation | Rust µs | Go µs | Rust / Go |
| --- | ---: | ---: | ---: |
| adaptor/pre-sign | 939.13 | 847.50 | 1.11× |
| batch/verify-8 | 811.13 | 3672.33 | 0.22× |
| hd/hardened-private | 1.04 | 0.66 | 1.59× |
| hd/normal-private | 235.26 | 113.52 | 2.07× |
| musig2/two-party-round | 5620.67 | 7466.52 | 0.75× |
| schnorr/sign+self-verify | 921.95 | 800.88 | 1.15× |
| schnorr/verify | 451.96 | 593.59 | 0.76× |

The largest difference here was the eight-signature batch. The Rust API
uses RustCrypto's variable-time multiscalar multiplication, and the Go API
parses signatures into objects before calling the batch verifier. This
measures the complete calls shown below. It does not isolate the cost of
any one curve operation or predict performance on other hosts.

## Workloads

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

## Reproduce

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
