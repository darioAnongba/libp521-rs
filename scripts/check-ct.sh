#!/bin/sh
# Linux, with Valgrind and a C compiler. Keep annotations out of normal builds.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/p521-ct.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cc -O2 -Wall -Werror -c scripts/ct/mark.c -o "$tmp/mark.o"
# Link before libc so the ARM64 stack protector can resolve its guard.
ar rcs "$tmp/libct_mark.a" "$tmp/mark.o"
rustc --edition=2024 --crate-name ct_probe --crate-type rlib -O scripts/ct/probe.rs -o "$tmp/libct_probe.rlib"
# Keep the driver out of the shipped targets. Use the same locked package
# and let Cargo locate dependencies even with a non-default build directory.
# Give the driver access to raw Montgomery words without enabling other
# dev dependencies and their extra features (e.g. num-traits/std).
awk -v field="$(grep '^primefield = ' Cargo.toml)" '
    /^primefield = / { next }
    /^\[dev-dependencies\]/ { print field }
    { print }
' Cargo.toml > "$tmp/Cargo.toml"
cp Cargo.lock README.md "$tmp/"
cp -R src "$tmp/"
cp scripts/ct/run.rs scripts/ct/exercise.rs "$tmp/"
mkdir "$tmp/benches"
cp benches/protocols.rs "$tmp/benches/"
cat >> "$tmp/Cargo.toml" <<'EOF'

[[bin]]
name = "secret-flow"
path = "run.rs"
EOF
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$tmp/target}/p521-ct"
export CARGO_PROFILE_RELEASE_DEBUG=1
CARGO_ENCODED_RUSTFLAGS=$(printf '%s\037%s\037%s' --cfg=p521_ct "--extern=ct_probe=$tmp/libct_probe.rlib" "-Ldependency=$tmp")
export CARGO_ENCODED_RUSTFLAGS
cargo rustc --manifest-path "$tmp/Cargo.toml" --locked --release --bin secret-flow -- -L "native=$tmp" -l static=ct_mark
driver=$CARGO_TARGET_DIR/release/secret-flow
status=0
valgrind --error-exitcode=99 "$driver" control > "$tmp/control" 2>&1 || status=$?
if [ "$status" != 99 ] || ! grep -q 'Conditional jump' "$tmp/control" ||
   ! grep -q 'Use of uninitialised value' "$tmp/control"; then
    cat "$tmp/control" >&2
    exit 1
fi
valgrind --error-exitcode=99 --track-origins=yes "$driver"
