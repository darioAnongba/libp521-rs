#!/bin/sh
# Exercise the actual 64-bit Scalar backend selected by the package lock.
set -eu
cd "$(dirname "$0")/.."
cargo metadata --locked --format-version 1 >/dev/null
# Keep Cargo's target selection identical in both passes. The second
# selects cmov's portable Rust implementation because Kani cannot model
# inline assembly. Do not apply the fallback to the arithmetic proofs.
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
# Only generator::digits stubs Scalar::to_repr to supply all 66-byte
# inputs. Kani scopes this replacement to that one harness.
check_scalars() {
    cargo kani -Z stubbing --tests --lib --default-unwind 12 --jobs 2 \
        --output-format terse --harness "$1"
}
echo "Checking native scalar arithmetic and generator recoding"
check_scalars scalar_proofs::
echo "Checking portable scalar parsing, equality, key validation and selection"
RUSTFLAGS=--cfg=miri check_scalars scalar_proofs::portable::
