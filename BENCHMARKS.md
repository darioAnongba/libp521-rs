# Wallet benchmarks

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

## Effect of the Rust changes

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
