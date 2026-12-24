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
cargo test --locked --release --no-default-features
cargo test --locked --release --manifest-path interop/rustcrypto/Cargo.toml
cargo tree --locked --edges normal,build
cargo bench --locked --bench backends
RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps
lean -DwarningAsError=true lean/Invariants.lean
lean -DwarningAsError=true lean/Generator.lean
cargo bench --locked --bench protocols
cargo bench --locked --bench verification -- --noplot --sample-size 30 --warm-up-time 1 --measurement-time 3
```

The consumer tree must exclude the RustCrypto reference. Run the
[fastp comparison](interop/fastp/README.md) to check the vendored source
against its pin and exercise the standalone draft 4 adapter. The
`backends` bench compares the full default wallet with the frozen
reference in one process. Use the same machine and Cargo profile.

## C interoperability and benchmarks

For the [three-way draft 4 comparison](BENCHMARKS.md), use Go 1.24 or newer,
a C99 compiler (`cc`), GNU make, Python 3 and stable Rust. Use the pinned Go
v4 worktree below or fetch both references into empty directories.

```sh
git init ../libsecp521r1
git -C ../libsecp521r1 fetch --depth=1 https://github.com/rbitcoin-org/libsecp521r1.git 97dcedb26a5000517dc387377a9b2e845e0317d5
git -C ../libsecp521r1 checkout --detach FETCH_HEAD
git init ../libp521-v4
git -C ../libp521-v4 fetch --depth=1 https://github.com/Roasbeef/libp521.git e364d0ebb30a5dd95b92aaf2c6e1d36c87671b14
git -C ../libp521-v4 checkout --detach FETCH_HEAD
scripts/compare-c.py --test ../libsecp521r1 --go ../libp521-v4
scripts/compare-c.py ../libsecp521r1 --go ../libp521-v4
```

The `--test` command cross-checks the synthetic outputs and exercises each
call once. HD checks include a cold private child, every private node along
`m/84'/0'/0'/0/42` and all 100 public envelopes from private siblings
0 through 99. Keep seed expansion outside the timer. Never reuse a Rust
parent point in the cold or path workloads.

The second command also collects timings. Omit `--go` and its path
for the Rust and C comparison alone. Use an idle host and record CPU, draft,
compilers and build flags. Only the temporary benchmark package links C.
The [Go adapter](interop/wallet_test.go) runs inside a temporary copy of the
Go module so it can use the pinned HD identifier function. Neither checkout
is modified. Update the driver, both workflows and benchmark notes together
when changing a pin.

The historical `scripts/compare.py /path/to/libp521` uses Go at `848ce8e`
and measures bare HD derivation. Its HD rows cover different work.

Use the `verification` benchmark above to measure key setup separately.
It includes point operations, first use of a fresh private node and direct
and prepared verification for each draft. For comparison across revisions
keep the compiler, CPU and Cargo profile fixed. Do not include setup in
only one side of a comparison.

The manual [Wallet benchmarks workflow](.github/workflows/benchmarks.yml)
runs all three libraries and the separate verification measurements on
one Linux runner. Optionally pass the full SHA of an ancestor with the
same C pin to run a Rust and C baseline first. Both revisions must have
`scripts/compare-c.py`.
The run summary includes the medians. See the job log for the runner CPU
and toolchain. Do not use the results as pass/fail thresholds.

## SHRINCSnet regtest

`cargo test --locked --release --test tapscript` runs the 49 offline
fixtures. For the live test use Python 3.11+, a C++ compiler, CMake, Ninja
and Boost headers. Build the exact [bitcoin-dev #120](https://github.com/shrincsnet/bitcoin-dev/pull/120)
revision in a separate directory. From this crate, with `work` set to
an empty absolute test directory, run

```sh
git init "$work/node"
git -C "$work/node" fetch --depth=1 https://github.com/shrincsnet/bitcoin-dev.git dce96a5918a795d4e46e14d90bab58685b46ff9e
git -C "$work/node" checkout --detach FETCH_HEAD
cmake -G Ninja -S "$work/node" -B "$work/build" -DENABLE_WALLET=OFF -DENABLE_IPC=OFF -DBUILD_TESTS=OFF
cmake --build "$work/build" --parallel 4 --target bitcoind bitcoin-cli
scripts/check-regtest.sh "$work/node" "$work/build/bin"
```

The runner checks the revision and fixture bytes, then creates a private
regtest directory with P2P disabled and standard relay policy enabled.
It sets P2MR and HashCover to height 1 and P-521 to height 105. A draft 4
P2MR spend must cross the policy boundary at activation. A Taproot script
spend adds an explicit SIGHASH_ALL byte. The second P2MR path requires
secp256k1, P-521 and a stateless SHRINCS signature from the node's Python
test helper. Each corrupted signature must fail individually. The mined
transactions must match the submitted witnesses. These heights apply only
to this local chain. The script removes its data directory on exit.

## Reference vectors

Use a clean [libp521](https://github.com/Roasbeef/libp521) checkout for each draft.
Both scripts select the draft from the exact commit and reject unknown
revisions. With a local upstream clone, create detached worktrees once.

```sh
git -C /path/to/libp521 worktree add --detach ../libp521-v4 e364d0ebb30a5dd95b92aaf2c6e1d36c87671b14
git -C /path/to/libp521 worktree add --detach ../libp521-v5 53f98476a83cc1d8c08920dbde0baa3b359eefb0
git -C /path/to/libp521 worktree add --detach ../libp521-v6 a19d6d29309f57b46885c9ead8d6605faef9c403
for draft in v4 v5 v6; do
    scripts/check-reference.sh "/path/to/libp521-$draft"
    scripts/check-go.sh "/path/to/libp521-$draft"
done
```

Run the separate scalar primality and total inversion check once.

```sh
scripts/check-prime.sh /path/to/libp521-v6
```

This step uses Lake from the pinned Lean toolchain. It fetches the
upstream mathlib dependencies and the relevant cache entries on the
first run. Keep the checkout clean. The remaining checks work without
mathlib.

The reference script compiles both upstream Lean oracles and the local
proofs in a temporary directory. It compares the full expanded outputs
with `packed66`, `short256` and `masked521` respectively. For drafts 5 and 6
it also checks both compact generators. Rust fixtures use the first six
rows of `shake256.txt` and all of `session.txt`, `preprocess.txt`,
`tweaked.txt`, `adaptor.txt` and `hd.txt`. HD records repeat the normal
label for two depths. Keep their order. Never regenerate expected bytes
from the Rust implementation.

The Go script requires Go 1.24 or later. It runs upstream tests and builds
a temporary peer for the opt-in `tests/go.rs` suite. For each seed length
from 32 through 64, the test compares derived keys, chain codes, signatures,
adaptor completion and extraction. Both implementations accept the same
valid batches and reject a modified message. One signer in each language
then exchanges fresh MuSig2 commitments and shares. Both combiners must
agree on the full signature with both given and sorted roster orders.
The peer also compares 528 parser inputs as packed points, private keys
and scalar responses, plus compressed SEC1 for accepted points. It
checks all 256 final signature headers against the Go parser. Draft 4 also checks separation from the first
three historical profiles. The ordinary Rust suite checks separation
among drafts 4, 5 and 6. Never send real
secrets to this harness.

When changing profiles, update the pin, transcript, proofs and fixtures
together. Document the incompatibility and retain rejection tests. Never
fall back to another profile after verification fails.

## Rust proofs and secret-flow checks

On Linux, install Valgrind with its headers, a C compiler and `ar`. Use rustup
for Kani's toolchain. Run these from the root of this checkout.

```sh
rustfmt --edition=2024 --check scripts/ct/*.rs verify/*.rs tests/support/*.rs
scripts/check-ct.sh
CARGO_PROFILE_RELEASE_LTO=thin scripts/check-ct.sh
cargo install --locked --version 0.68.0 kani-verifier
cargo kani setup
scripts/check-wire.sh
scripts/check-scalars.sh
```

The scalar and arithmetic trace checks exercise the frozen RustCrypto
reference. They require a 64-bit machine and
Python 3. Run `scripts/check-arithmetic.sh` with Lean and stable Rust to
compare intermediate states. It uses a temporary copy of the locked
dependency and changes only the temporary package's source mapping.
[The extractor](verify/backend.py) checks the digests of the three private
source files before preparing either check. When upgrading `crypto-bigint`,
review those files against [the models](lean/README.md) before updating
the digests.

Use `scripts/check-scalars.sh` to supply the extracted helpers to Kani.
It checks the reference backend, then uses `cfg(miri)` to select portable Rust
for operations that would otherwise reach inline assembly. The second pass
is a functional check of that configuration. The third pass checks the
SafeGCD wide arithmetic in a temporary package. It uses the default
backend. The widening loop uses symbolic products, with the multiply-add
primitive checked independently in the first pass.
The [proof map](lean/README.md) describes the assumptions and the separate
checks on native implementations.

Keep both negative controls active and keep declassification limited to
the outputs described in [SECURITY.md](SECURITY.md). Update the proof map
when changing a modeled operation.

Contributions are licensed under the [MIT license](LICENSE).
