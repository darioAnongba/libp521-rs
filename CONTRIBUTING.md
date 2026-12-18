# Contributing

Start with a small behavior change and a regression test. Explain which
draft rule or invariant it exercises. Keep protocol changes separate from
performance work.

## Local checks

Use stable Rust with rustfmt and Clippy. With elan installed,
`lean-toolchain` selects the same Lean version as the reference.

```sh
cargo fmt --check
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked --release
RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps
lean -DwarningAsError=true lean/Invariants.lean
lean -DwarningAsError=true lean/Generator.lean
cargo bench --locked --bench protocols
```

Run `scripts/compare.py /path/to/libp521` with Python 3 to reproduce the
[benchmark comparison](BENCHMARKS.md). Record CPU, compiler, build flags and draft.
Signing includes self-verification. The two-party benchmark includes
randomness and both signers, with roster construction outside the timer.

## Reference vectors

Use a clean checkout of [libp521](https://github.com/Roasbeef/libp521)
at `848ce8e45789d1e3e310203b5d0944752354abce`. From this repository run

```sh
scripts/check-reference.sh /path/to/libp521
scripts/check-go.sh /path/to/libp521
```

The reference script compiles both upstream Lean oracles and the local
proofs in a temporary directory. It checks both sets of full outputs against
upstream `testdata/packed66` and
compares our fixtures without rewriting them. We use the first six rows
of `shake256.txt` and every row of `session.txt`, `preprocess.txt` and
`tweaked.txt` for MuSig2. The complete `adaptor.txt` covers both commitment
parities, verified completion and extraction. `hd.txt` covers the binary
envelope, identifiers and fingerprints.

The Go script requires Go 1.24 or later. It runs upstream tests and builds
a temporary peer for the opt-in `tests/go.rs` suite. For each seed length
from 32 through 64, the test compares derived keys, chain codes, signatures,
adaptor completion and extraction. Both implementations accept the same
valid batches and reject a modified message. One signer in each language
then exchanges fresh MuSig2 commitments and shares. Both combiners must
agree on the full signature with both given and sorted roster orders.
The peer also compares 528 parser inputs as packed points, private keys
and scalar responses, plus compressed SEC1 for accepted points. The suite
checks separation from all three earlier profiles. Never send real
secrets to this harness.

When changing profiles, update the pin, transcript, proofs and fixtures
together. Document the incompatibility and retain rejection tests. Never
fall back to another profile after verification fails.

## Rust proofs and secret-flow checks

On Linux, install Valgrind with its headers and a C compiler. Use rustup
for Kani's toolchain. Run these from the root of this checkout.

```sh
rustfmt --edition=2024 --check scripts/ct/*.rs verify/*.rs
scripts/check-ct.sh
CARGO_PROFILE_RELEASE_LTO=thin scripts/check-ct.sh
cargo install --locked --version 0.68.0 kani-verifier
cargo kani setup
scripts/check-wire.sh
scripts/check-scalars.sh
```

The scalar checks require a 64-bit machine. The script first checks the
default arithmetic backend, then uses `cfg(miri)` to select portable Rust
for operations that would otherwise reach inline assembly. Kani runs both
passes. The second pass is a functional check of that configuration.
The [proof map](lean/README.md) describes the assumptions and the separate
checks on native implementations.

Keep both negative controls active and keep declassification limited to
the outputs described in [SECURITY.md](SECURITY.md). Update the proof map
when changing a modeled operation.

Contributions are licensed under the [MIT license](LICENSE).
