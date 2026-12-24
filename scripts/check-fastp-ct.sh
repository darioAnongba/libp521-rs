#!/bin/sh
# Linux with Valgrind. Instrument a disposable copy of the standalone export.
set -eu
pkg=$(cd "${1:?pass the exported hashstone-fastp directory}" && pwd)
cd "$(dirname "$0")/.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/fastp-ct.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cc -O2 -Wall -Werror -c scripts/ct/mark.c -o "$tmp/mark.o"
ar rcs "$tmp/libct_mark.a" "$tmp/mark.o"
rustc --edition=2024 --crate-name ct_probe --crate-type rlib -O scripts/ct/probe.rs -o "$tmp/libct_probe.rlib"
cp "$pkg"/Cargo.* "$tmp/"
cp -R "$pkg/src" "$pkg/upstream" "$tmp/"
cp scripts/ct/fastp.rs "$tmp/"
cp "$pkg/checks/fixture.rs" "$tmp/"
cat >> "$tmp/Cargo.toml" <<'EOF'

[[bin]]
name = "fastp-flow"
path = "fastp.rs"
EOF

# Mark only final validity bits and the public key and commitment. fastp's
# public_key calls run = check(call(...)). Annotate the bit before check
# branches on it. Fail closed if any pinned insertion site changes.
python3 - "$tmp" <<'PY'
from pathlib import Path
import sys

def change(path, old, new):
    file = Path(sys.argv[1]) / path
    text = file.read_text()
    if text.count(old) != 1:
        raise SystemExit(f"unexpected instrumentation site in {path}")
    file.write_text(text.replace(old, new))

args = 'program, self.c.memory_for_base(&mut w.p), tables, (&d.0, &[]), point.as_flattened_mut()'
change('upstream/rust/src/curve.rs', f'self.run({args})?;', f'check(ct_probe::public(self.call({args})))?;')
valid = '(any != 0) & canonical(x)'
change('src/scalar_bytes.rs', valid, f'ct_probe::public({valid})')
change('src/signing.rs', '    x\n}', '    ct_probe::public(x)\n}')
# All private response and point comparisons share the same predicate.
change('src/signing.rs', 'pub(super) fn response_matches(', """
pub(super) fn response_matches(c: &Extra<'_, 66>, w: &mut Work, p: Option<Point<66>>, s: &Secret<66>) -> bool {
    ct_probe::public(compare_inner(c, w, p, s))
}
fn compare_inner(""")
PY
export CARGO_TARGET_DIR="$tmp/target" CARGO_PROFILE_RELEASE_DEBUG=1
CARGO_ENCODED_RUSTFLAGS=$(printf '%s\037%s' "--extern=ct_probe=$tmp/libct_probe.rlib" "-Ldependency=$tmp")
export CARGO_ENCODED_RUSTFLAGS
cargo rustc --manifest-path "$tmp/Cargo.toml" --locked --release --no-default-features --bin fastp-flow -- -L "native=$tmp" -l static=ct_mark
driver=$CARGO_TARGET_DIR/release/fastp-flow
status=0
valgrind --error-exitcode=99 "$driver" control > "$tmp/control" 2>&1 || status=$?
if [ "$status" != 99 ] || ! grep -q 'Conditional jump' "$tmp/control" ||
   ! grep -q 'Use of uninitialised value' "$tmp/control"; then
    cat "$tmp/control" >&2
    exit 1
fi
valgrind --error-exitcode=99 --track-origins=yes "$driver"
