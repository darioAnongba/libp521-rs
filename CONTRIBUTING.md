# Contributing

Start with a small, scoped change and a regression test. Keep protocol or wire
changes separate from performance optimizations. Never regenerate expected test
vectors from Rust output.

## Commit style

Keep history clean with small, atomic commits that each cover one logical
change:

- **Subject line:** `<subsystem>: <imperative summary>` (<= 72 chars, lowercase
  after the colon, no trailing period). Common prefixes: `secp521r1`, `fastp`,
  `ct`, `test`, `bench`, `ci`, `docs`, `cleanup`.
- **Body:** Leave a blank line after the subject and add a concise prose body
  (wrapped around 72 columns) explaining *what* changed and *why*, including
  any spec references, tradeoffs, or verification notes.
- **Separation of concerns:** Split protocol/wire changes, `fastp` bridge
  additions, constant-time fixes, test vectors, CI updates, and documentation
  into separate commits so each step reviews and reverts cleanly.
- **Pre-commit checks:** Ensure `cargo fmt --check`, `clippy`, release tests,
  and the minimal dependency-tree checks pass before committing.

## Local checks

Use stable Rust (MSRV 1.89) with `rustfmt` and `clippy`:

```sh
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo clippy --all-targets --all-features -- -D warnings
cargo clippy --lib --no-default-features -- -D warnings
cargo clippy --lib --no-default-features --features alloc -- -D warnings
cargo clippy --lib --no-default-features --features cshake -- -D warnings
cargo clippy --lib --no-default-features --features adaptor -- -D warnings
cargo clippy --lib --no-default-features --features musig2 -- -D warnings
cargo clippy --lib --no-default-features --features hd -- -D warnings
cargo clippy --lib --no-default-features --features serde -- -D warnings
cargo clippy --lib --no-default-features --features rand-core -- -D warnings
cargo test --release
cargo test --release --all-features
cargo test --release --no-default-features
cargo test --release --no-default-features --features asm
cargo test --release --no-default-features --features std
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --all-features
cargo bench --bench schnorr -- --test
cargo package --locked
```

Verify the dependency trees remain minimal:

```sh
# Default (std + asm): must contain only secp521r1 and getrandom (+ cfg-if/libc).
cargo tree --edges normal,build --prefix none
# Zero-alloc no_std: must contain only secp521r1 (zero external dependencies).
cargo tree --no-default-features --edges normal,build --prefix none
```

## Secret-flow checks (Linux)

With Valgrind (and headers) and a C compiler installed on Linux:

```sh
rustfmt --edition=2024 --check scripts/ct/*.rs scripts/interop/*.rs
scripts/check-ct.sh
CARGO_PROFILE_RELEASE_LTO=thin scripts/check-ct.sh
```

## Cross-implementation checks

Each script builds a temporary Rust driver (without modifying `Cargo.toml` or
`Cargo.lock`) and cross-verifies against a pinned upstream commit (pass a local
checkout path as `$1` to run offline):

```sh
scripts/interop/check-python.sh  # BitcoinWaystone/bips PR #3 reference.py (32ad551193)
scripts/interop/check-c.sh       # rbitcoin-org/libsecp521r1 (56913fb391)
scripts/interop/check-go.sh      # Roasbeef/libp521 (47c384f558, core + experimental)
```

## Formal verification & fuzzing

With `cargo-hax` (`v0.5.1`) and `elan`/`lake` installed (toolchain pinned in
`verify/lean/proofs/lean/lean-toolchain`):

```sh
# Optional on first run: fetch prebuilt Mathlib oleans instead of building locally
(cd verify/lean/proofs/lean && lake exe cache get)

scripts/check-lean.sh
```

With `kani-verifier` installed (`cargo install --locked --version 0.68.0 kani-verifier && cargo kani setup`):

```sh
scripts/check-kani.sh
```

With nightly Rust and `cargo-fuzz`:

```sh
cargo +nightly fuzz run parse_and_verify
cargo +nightly fuzz run batch_verify
```

## Reference test vectors

- `tests/vectors/bip-schnorr-secp521r1/`: `test-vectors.csv` (103 Schnorr
  vectors) and `point-test-vectors.csv` (13 point vectors) from the
  `bip-schnorr-secp521r1` draft (`32ad551193`).
- `tests/vectors/experimental/`: pinned from
  [`Roasbeef/libp521`](https://github.com/Roasbeef/libp521) (`47c384f558`)
  for the opt-in `adaptor`, `musig2`, and `hd` modules.

Contributions are licensed under the [MIT license](LICENSE).
