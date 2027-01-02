# Lean 4 Equivalence Verification (`hax` / `aeneas`)

This directory extracts the production safe Rust protocol layer of `secp521r1`
directly via `#[path = ...]` (zero duplicated Rust source) using
`cargo-hax into lean` (`charon` + `aeneas`) and proves it equivalent in Lean 4
to the unmodified `WaystoneWire`, `WaystoneHash`, `WaystoneGroup`, and
`WaystoneDecision` specification files from
[`Roasbeef/libp521`](https://github.com/Roasbeef/libp521) (`schnorr/waystone` @
`47c384f558`).

## What is proved

Every theorem is checked by the Lean 4 kernel with zero `sorry`, zero
`bv_decide` / `native_decide`, and an automated `#eval` `collectAxioms` audit
confirming dependence **only** on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Canonical field & scalar predicates** (`src/scalar_bytes.rs` → `WaystoneEquiv.lean`):
   - `canonical_field` ↔ `bytesToNat x < 2^521 - 1`
   - `canonical_scalar` ↔ `bytesToNat x < n`
   - `valid_secret` ↔ `0 < bytesToNat x < n`
2. **Wire codecs** (`src/wire.rs` → `WaystoneEquiv.lean`):
   - `encode_point` / `typed_point_to_sec1` ↔ `WaystoneWire.point`
   - `encode_sec1` / `validate_sec1_header` ↔ SEC 1 compressed format
   - `encode_secret` / `decode_secret` ↔ `WaystoneWire.secret`
   - `encode_signature` / `decode_signature` ↔ `WaystoneWire.signature`
3. **SHA-256 & tagged challenge hash** (`src/sha256.rs` → `WaystoneHashEquiv.lean`, `WaystoneChallengeEquiv.lean`):
   - `compress_block` ↔ `WaystoneHash.compress`
   - `Sha256::{new, from_midstate, update_const, update, finalize}` ↔ `WaystoneHash.digest`
   - `tagged_midstate` & `MIDSTATE_CHALLENGE` ↔ BIP 340 tagged hash midstate
   - `challenge` ↔ `WaystoneHash.challenge`
4. **Top-level verifier acceptance** (`WaystoneDecisionEquiv.lean`):
   - Composed extracted Rust pipeline (`typed_point_to_sec1` → `CurveOracle.decompress`
     → `encode_point` → `decode_signature` → `challenge` → `CurveOracle.verify_short`)
     accepts **iff** `waystoneConcrete` holds, which instantiates
     `WaystoneDecision.accepts` identically to `P521.Waystone.Refinement.concrete`
     from `Roasbeef/libp521@47c384f558`.

## Trust boundary

- **Proved in Lean 4:** All safe Rust canonicality checks, wire encoding/decoding,
  SHA-256 compression/padding/chunking, BIP 340 tagged challenge transcript, and
  verifier control flow.
- **Outside the Lean 4 kernel:** `src/fastp/` curve/field arithmetic and assembly
  (abstracted by `CurveOracle` in `WaystoneDecisionEquiv.lean`, and tested by
  Kani bounded symbolic proofs in `verify/proofs.rs`, Valgrind Memcheck taint
  checks, ASan libFuzzer, and Python/C/Go cross-implementation suites), plus the
  `hax`/`charon`/`aeneas` extraction frontend and `rustc`/LLVM code generation.

## Vendored upstream specification

The four files under `proofs/lean/Secp521r1LeanCheck/Spec/` are copied verbatim
from `Roasbeef/libp521` commit `47c384f558` (`lean/Waystone{Wire,Hash,Group,Decision}.lean`).

## Running locally

Requires `cargo-hax` (`v0.5.1`) and `elan`/`lake` (toolchain pinned in
`proofs/lean/lean-toolchain`):

```sh
# Optional: fetch prebuilt Mathlib oleans instead of compiling Mathlib locally
(cd verify/lean/proofs/lean && lake exe cache get)

scripts/check-lean.sh
```
