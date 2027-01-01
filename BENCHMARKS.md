# Benchmarks

All measurements below were collected locally on the same machine under matching
optimization flags. Treat timings as single-host observations, not guarantees on
other microarchitectures.

## Apple M4 Pro head-to-head (`bip-schnorr-secp521r1`)

**Host:** Apple M4 Pro · `arm64-apple-darwin` · `rustc 1.99.0` (`--release`) ·
Apple Clang `21.0.0` (`-O3`).  
**References:**
- Upstream C `libsecp256k1` (BIP 340, `ECMULT_WINDOW_SIZE=15`) and C
  [`rbitcoin-org/libsecp521r1`](https://github.com/rbitcoin-org/libsecp521r1)
  at `56913fb3918f76b78fba62f985042bd6512042ce` (`ECMULT_WINDOW_SIZE=13`,
  Karatsuba 9×58 field, 256-bit short-challenge verify, tangent doubling).
- RustCrypto [`p521`](https://crates.io/crates/p521) `0.14.1` (`arithmetic`,
  `precomputed-tables`).
- This crate (`secp521r1`) with `fastp` portable Rust (`--no-default-features --features std`)
  and `fastp` AArch64 NEON assembly (default `std,asm`).

**Methodology:** Identical 64 distinct keys and 32-byte messages from
`libsecp521r1/p521/perf/verify_bench_p521.c`, timed across **7 rounds × 40 × 64
signatures** (7 rounds × 4 × 64 for RustCrypto). Values are **best-of-7
microseconds per signature** (matching `libsecp521r1`'s `verify_bench`
convention); medians are shown in the second table below. Ratios and equivalent
50-weight sigop costs are relative to upstream `libsecp256k1` BIP 340
`parse + verify` (`14.82 µs`).

| Operation (µs/sig, best of 7×40×64) | C `libsecp256k1` (BIP 340) | RustCrypto `p521` `0.14` | C `libsecp521r1` (`56913fb`) | Rust `secp521r1` (portable) | **Rust `secp521r1` (`asm`)** | `asm` vs C `libsecp521r1` | `asm` / `secp256k1` (weight) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Key parse (single) | 2.10 | 9.03 | 6.50 | 5.43 | **5.43** | 1.20× faster | 2.59× |
| Single verify (cached key) | 12.67 | 316.62 | 57.22 | 57.53 | **40.27** | 1.42× faster | 3.18× |
| Single parse + verify | 14.82 | ~325.6 | 64.19 | 63.42 | **45.90** | 1.40× faster | **3.10× (w=155)** |
| Prepared verify (`Verifier`) | — | — | — | 20.53 | **15.90** | 3.60× faster | **1.25×** *(vs verify)* |
| Sign + self-verify | 8.74\* | >390\*\* | 88.64 | 93.80 | **55.43** | 1.60× faster | — |
| Sign (prepared self-verify) | — | — | — | 65.57 | **39.17** | 2.26× faster | — |
| Batch-64 distinct (cached) | — | — | 34.06 | 26.22 | **20.65** | 1.65× faster | 1.63× *(vs verify)* |
| Batch-64 distinct (parse + verify) | 14.82 | — | 40.59 | 31.87 | **25.23** | 1.61× faster | **1.70× (w=85)** |
| Batch-64 same-key (cached) | — | — | — | 15.57 | **12.41** | — | **0.98×** *(vs verify)* |

\*`libsecp256k1` `secp256k1_schnorrsig_sign32` does not perform a signing self-check.  
\*\*RustCrypto `p521` `k*G` alone is `73.65 µs`; `s*G - e*P` verify math is `316.62 µs`.

### Best vs median stability (`secp521r1`, 7 rounds × 40 × 64)

| Operation (µs/sig) | `fastp` portable best | `fastp` portable median | `fastp` asm best | `fastp` asm median |
| --- | ---: | ---: | ---: | ---: |
| Key parse (single) | 5.43 | 5.50 | 5.43 | 5.48 |
| Verify (cached) | 57.53 | 58.31 | 40.27 | 40.53 |
| Parse + verify | 63.42 | 63.88 | 45.90 | 46.18 |
| Prepared verify | 20.53 | 20.84 | 15.90 | 16.07 |
| Sign + self-verify | 93.80 | 94.13 | 55.43 | 56.39 |
| Sign (prepared self-verify) | 65.57 | 65.94 | 39.17 | 39.32 |
| Batch-64 distinct (cached) | 26.22 | 26.69 | 20.65 | 21.08 |
| Batch-64 distinct (parse+verify) | 31.87 | 32.01 | 25.23 | 25.57 |
| Batch-64 same-key (cached) | 15.57 | 15.80 | 12.41 | 12.64 |

## Where the speedup comes from

1. **256-bit challenge 43-column comb with zero `fe_sqrt(R)` (`verify_short`):**
   `bip-schnorr-secp521r1` uses a 256-bit SHA-256 challenge `e`. Instead of
   decompressing `R` (519 squarings) and running Antipa half-GCD with two
   261-bit combs (`348 + 87 = 435` doublings), `verify_short` builds a 6-tooth
   43-column comb for `P` (`215` doublings, 32 entries over common `Z` with
   zero inversions), combines it with `G`'s 8-column precomputed comb in `43`
   doublings (`258` doublings total), checks `X == x(R) * F^2` with zero
   inversions, and runs a single safeGCD inversion for `y(R)` parity only when
   `X` matches.
2. **8-column prepared dual comb (`verify_prepared_short`):**
   `PublicKey::prepare_verifier` builds a `~220 KiB` `PUBLIC` comb for `P`
   (~370 µs one-time setup). Repeated verification computes `s*G - e*P` in
   **8 doublings total** (`15.90 µs`), paying back setup in ~15 verifications.
3. **Scalar 9×58 single-point decompression vs 16-point SIMD batch decompression:**
   On Apple Silicon NEON (`Neon521`), 2-lane vector squaring has higher
   single-element latency than scalar 64-bit `u128` 9×58 squaring (`10.3 µs`
   vs `5.43 µs` for a single 519-squaring root), whereas 16-point batch
   decompression fills the SIMD lanes and drops amortized parsing to
   `4.58 µs/key` (`25.23 - 20.65 µs`). Using the scalar 9×58 field for single
   `PublicKey::from_bytes` and `fastp`'s 16-point batch lift for
   `batch::verify_encoded` gets the fastest path in both regimes.
4. **Secret-safe fast signing self-check:**
   Signing keeps `s` on `fastp`'s constant-time fixed-base path (`secret_point`)
   while computing `R + e*P` via the 43-column 256-bit comb (`55.43 µs` total)
   or the 8-column prepared table (`39.17 µs` total).

## Reproducing local Criterion benchmarks

```sh
cargo bench --bench schnorr
```
