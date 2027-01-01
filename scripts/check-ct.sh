#!/bin/sh
# Linux, with Valgrind (and headers) and a C compiler.
# Keeps taint annotations out of normal builds.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/secp521r1-ct.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT

cc -O2 -Wall -Werror -c scripts/ct/mark.c -o "$tmp/mark.o"
ar rcs "$tmp/libct_mark.a" "$tmp/mark.o"
rustc --edition=2024 --crate-name ct_probe --crate-type rlib -O scripts/ct/probe.rs -o "$tmp/libct_probe.rlib"

cp Cargo.toml Cargo.lock README.md "$tmp/"
cp -R src benches "$tmp/"
cp scripts/ct/run.rs "$tmp/"

cat >> "$tmp/Cargo.toml" <<'EOF'

[[bin]]
name = "secret-flow"
path = "run.rs"
EOF

export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$tmp/target}/secp521r1-ct"
export CARGO_PROFILE_RELEASE_DEBUG=1
CARGO_ENCODED_RUSTFLAGS=$(printf '%s\037%s\037%s' --cfg=secp521r1_ct "--extern=ct_probe=$tmp/libct_probe.rlib" "-Ldependency=$tmp")
export CARGO_ENCODED_RUSTFLAGS

# Exercise portable Rust (no assembly) across std + cshake + experimental.
cargo rustc --manifest-path "$tmp/Cargo.toml" --locked --release \
  --no-default-features --features "std,cshake,experimental" \
  --bin secret-flow -- -L "native=$tmp" -l static=ct_mark

driver=$CARGO_TARGET_DIR/release/secret-flow
status=0
valgrind --error-exitcode=99 "$driver" control > "$tmp/control" 2>&1 || status=$?
if [ "$status" != 99 ] || ! grep -q 'Conditional jump' "$tmp/control" ||
   ! grep -q 'Use of uninitialised value' "$tmp/control"; then
    cat "$tmp/control" >&2
    exit 1
fi
valgrind --error-exitcode=99 --track-origins=yes "$driver"
