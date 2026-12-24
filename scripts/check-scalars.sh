#!/bin/sh
# Exercise the actual 64-bit Scalar backend selected by the package lock.
set -eu
cd "$(dirname "$0")/.."
# Private helpers are read from the fingerprinted, locked source.
tmp=$(mktemp -d "${TMPDIR:-/tmp}/p521-scalar.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export P521_BACKEND="$tmp"
python3 verify/backend.py kani "$tmp"

# Keep Cargo's target selection identical in both passes. The second
# selects cmov's portable Rust implementation because Kani cannot model
# inline assembly. Do not apply the fallback to the arithmetic proofs.
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
# These first two passes stub only generator recoding's byte input
# and the Montgomery conversions in the byte-order check.
check_scalars() {
    (cd interop/rustcrypto && cargo kani -Z stubbing --tests --lib --default-unwind 12 --jobs 2 \
        --output-format terse --harness "$1")
}
echo "Checking native scalar arithmetic, SafeGCD steps and generator recoding"
check_scalars scalar_proofs::
echo "Checking portable scalar parsing, byte order, equality, key validation and selection"
RUSTFLAGS=--cfg=miri check_scalars scalar_proofs::portable::

# Only the widening loop substitutes carrying_mul_add. retrieve_column
# checks that primitive on all four inputs in the first pass.
echo "Checking SafeGCD wide helpers inside the locked backend"
mkdir "$tmp/wide"
python3 verify/backend.py wide "$tmp/wide"
(
    cd "$tmp/wide"
    cp Cargo.lock Cargo.lock.before
    CARGO_NET_OFFLINE=true cargo kani -Z stubbing --tests --lib --default-unwind 12 --jobs 2 \
        --output-format terse
    cmp Cargo.lock.before Cargo.lock
)
