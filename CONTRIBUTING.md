# Contributing

Start with a small, scoped change and a regression test. Keep protocol or wire
changes separate from performance optimizations. Never regenerate expected test
vectors from Rust output.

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
cargo test --release
cargo test --release --all-features
cargo test --release --no-default-features
cargo test --release --no-default-features --features asm
cargo test --release --no-default-features --features std
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --all-features
cargo bench --bench schnorr -- --test
```

Verify the dependency trees remain minimal:

```sh
# Default (std + asm): must contain zero Keccak or RustCrypto crates.
cargo tree --edges normal,build --prefix none
# Zero-alloc no_std: must contain only secp521r1 and fastp.
cargo tree --no-default-features --edges normal,build --prefix none
```

## Secret-flow checks (Linux)

With Valgrind (and headers) and a C compiler installed on Linux:

```sh
rustfmt --edition=2024 --check scripts/ct/*.rs
scripts/check-ct.sh
CARGO_PROFILE_RELEASE_LTO=thin scripts/check-ct.sh
```

## Reference test vectors

- `tests/vectors/bip-schnorr-secp521r1/`: `test-vectors.csv` (103 Schnorr
  vectors) and `point-test-vectors.csv` (13 point vectors) from the
  `bip-schnorr-secp521r1` draft (`32ad551193`).
- `tests/vectors/experimental/`: pinned from
  [`Roasbeef/libp521`](https://github.com/Roasbeef/libp521) (`47c384f558`)
  for the opt-in `adaptor`, `musig2`, and `hd` modules.

Contributions are licensed under the [MIT license](LICENSE).
