#!/bin/sh
# Linux, with Valgrind and a C compiler. Keep annotations out of normal builds.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/p521-ct.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cc -O2 -Wall -Werror -c scripts/ct/mark.c -o "$tmp/mark.o"
rustc --edition=2024 --crate-name ct_probe --crate-type rlib -O scripts/ct/probe.rs -o "$tmp/libct_probe.rlib"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$tmp/target}/p521-ct"
export CARGO_PROFILE_RELEASE_DEBUG=1
cargo rustc --locked --release --lib -- --cfg p521_ct --extern "ct_probe=$tmp/libct_probe.rlib"
release=$CARGO_TARGET_DIR/release
rustc --edition=2024 -O -g -L "dependency=$release/deps" -L "dependency=$tmp" \
    --extern "p521_bitcoin=$release/libp521_bitcoin.rlib" --extern "ct_probe=$tmp/libct_probe.rlib" \
    -C "link-arg=$tmp/mark.o" scripts/ct/run.rs -o "$tmp/run"
status=0
valgrind --error-exitcode=99 "$tmp/run" control > "$tmp/control" 2>&1 || status=$?
if [ "$status" != 99 ] || ! grep -q 'Conditional jump' "$tmp/control"; then
    cat "$tmp/control" >&2
    exit 1
fi
valgrind --error-exitcode=99 --track-origins=yes "$tmp/run"
