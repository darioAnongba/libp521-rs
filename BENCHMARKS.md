# Benchmarks

Each table below was collected on a single host under matching optimization
flags. Treat timings as per-host observations, not guarantees on other
microarchitectures.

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
| Key parse (single) | 2.10 | 9.03 | 6.50 | 5.40 | **5.43** | 1.20× faster | 2.59× |
| Single verify (cached key) | 12.67 | 316.62 | 57.22 | 63.01 | **40.20** | 1.42× faster | 3.17× |
| Single parse + verify | 14.82 | ~325.6 | 64.19 | 68.72 | **46.13** | 1.39× faster | **3.11× (w=156)** |
| Prepared verify (`Verifier`) | — | — | — | 24.85 | **15.89** | 3.60× faster | **1.25×** *(vs verify)* |
| Sign + self-verify | 8.74\* | >390\*\* | 88.64 | 93.54 | **56.67** | 1.56× faster | — |
| Sign (prepared self-verify) | — | — | — | 65.67 | **39.66** | 2.23× faster | — |
| Batch-64 distinct (cached) | — | — | 34.06 | 24.36 | **19.13** | 1.78× faster | 1.51× *(vs verify)* |
| Batch-64 distinct (parse + verify) | 14.82 | — | 40.59 | 29.88 | **23.61** | 1.72× faster | **1.59× (w=80)** |
| Batch-64 same-key (cached) | — | — | — | 15.10 | **11.96** | — | **0.94×** *(vs verify)* |

\*`libsecp256k1` `secp256k1_schnorrsig_sign32` does not perform a signing self-check.  
\*\*RustCrypto `p521` `k*G` alone is `73.65 µs`; `s*G - e*P` verify math is `316.62 µs`.

### Best vs median stability (`secp521r1`, 7 rounds × 40 × 64)

| Operation (µs/sig) | `fastp` portable best | `fastp` portable median | `fastp` asm best | `fastp` asm median |
| --- | ---: | ---: | ---: | ---: |
| Key parse (single) | 5.40 | 5.51 | 5.43 | 5.58 |
| Verify (cached) | 63.01 | 63.94 | 40.20 | 40.60 |
| Parse + verify | 68.72 | 69.08 | 46.13 | 46.22 |
| Prepared verify | 24.85 | 25.04 | 15.89 | 16.05 |
| Sign + self-verify | 93.54 | 94.06 | 56.67 | 56.99 |
| Sign (prepared self-verify) | 65.67 | 66.24 | 39.66 | 40.26 |
| Batch-64 distinct (cached) | 24.36 | 24.55 | 19.13 | 19.35 |
| Batch-64 distinct (parse+verify) | 29.88 | 30.18 | 23.61 | 23.98 |
| Batch-64 same-key (cached) | 15.10 | 15.25 | 11.96 | 12.22 |

## Linux x86-64 Criterion benchmarks (`ubuntu-24.04`, AVX-512 IFMA)

**Host:** GitHub Actions `ubuntu-24.04` · `x86_64-unknown-linux-gnu` ·
AMD EPYC 9V74 (`avx2`, `bmi2`, `adx`, `avx512ifma`) · `rustc 1.100.1` ·
Criterion (`--sample-size 30 --warm-up-time 1 --measurement-time 3`,
[workflow run 53189996489](https://github.com/darioAnongba/libp521-rs/actions/runs/53189996489)).

Values are Criterion median estimates in microseconds per signature (batch rows
show total batch time divided by batch size):

| Operation (µs/sig) | `secp521r1` (portable) | **`secp521r1` (`asm`, AVX-512 IFMA)** | Speedup (`asm` vs portable) |
| --- | ---: | ---: | ---: |
| Key parse (single) | 15.94 | 16.17 | 0.99× *(scalar 9×58)* |
| Verify (cached) | 151.46 | **36.04** | 4.20× |
| Parse + verify | 166.55 | **52.09** | 3.20× |
| Prepare verifier (one-time) | 1,194.1 | **355.95** | 3.35× |
| Prepared verify | 51.46 | **13.40** | 3.84× |
| Sign + self-verify | 223.80 | **53.53** | 4.18× |
| Sign (prepared self-verify) | 150.03 | **36.99** | 4.06× |
| Batch-8 distinct (cached) | 115.28 *(922.2 µs)* | **28.06** *(224.5 µs)* | 4.11× |
| Batch-64 distinct (cached) | 63.18 *(4.04 ms)* | **16.20** *(1.04 ms)* | 3.90× |
| Batch-64 distinct (parse + verify) | 81.00 *(5.18 ms)* | **19.35** *(1.24 ms)* | 4.19× |
| Batch-64 same-key (cached) | 40.33 *(2.58 ms)* | **10.14** *(649 µs)* | 3.98× |

Note that 16-point AVX-512 IFMA batched decompression inside `batch::verify_encoded`
amortizes key parsing to **`3.15 µs/key`** (`19.35 - 16.20 µs`), compared to
`16.17 µs` for single-key scalar decompression.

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
   **8 doublings total** (`15.89 µs`), paying back setup in ~15 verifications.
3. **Scalar 9×58 single-point decompression vs 16-point SIMD batch decompression:**
   On Apple Silicon NEON (`Neon521`), 2-lane vector squaring has higher
   single-element latency than scalar 64-bit `u128` 9×58 squaring (`10.3 µs`
   vs `5.43 µs` for a single 519-squaring root), whereas 16-point batch
   decompression fills the SIMD lanes and drops amortized parsing to
   `4.48 µs/key` (`23.61 - 19.13 µs`). Using the scalar 9×58 field for single
   `PublicKey::from_bytes` and `fastp`'s 16-point batch lift for
   `batch::verify_encoded` gets the fastest path in both regimes.
4. **5-band short-challenge batch verification (`check_claims_short`):**
   Using positive odd 129-bit weights `w_i = 2*t_i + 1` and 256-bit challenges
   `e_i`, exact unsigned per-key sums `H_j = sum(w_i * e_i)` stay below
   `2^392 < 2^440`. Computing `Q_G = [(2*sum(w_i*s_i) + 2^441) mod n]G` once
   via `G`'s precomputed 8-column comb eliminates Band 5 (bits 440..527) across
   all key rows and replaces per-claim VM `RANGE`/`WEIGH`/`SIGNS` calls with
   native integer accumulation, dropping distinct-key `Batch-64` from
   `20.65 µs/sig` to `19.13 µs/sig` cached (`23.61 µs/sig` encoded).
5. **Secret-safe fast signing self-check:**
   Signing keeps `s` on `fastp`'s constant-time fixed-base path (`secret_point`)
   while computing `R + e*P` via the 43-column 256-bit comb (`56.67 µs` total)
   or the 8-column prepared table (`39.66 µs` total).

## Reproducing local Criterion benchmarks

```sh
cargo bench --bench schnorr
```
