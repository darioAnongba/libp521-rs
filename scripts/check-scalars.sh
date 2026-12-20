#!/bin/sh
# Exercise the actual 64-bit Scalar backend selected by the package lock.
set -eu
cd "$(dirname "$0")/.."
# SafeGCD is private. Read just its step and schedule from the selected
# dependency without changing the registry or the production build.
tmp=$(mktemp -d "${TMPDIR:-/tmp}/p521-scalar.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export P521_SAFEGCD="$tmp/safegcd.rs"
cargo metadata --locked --format-version 1 > "$tmp/metadata.json"
python3 - "$tmp/metadata.json" > "$P521_SAFEGCD" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

packages = json.loads(Path(sys.argv[1]).read_text())["packages"]
backend, = (p for p in packages if p["name"] == "crypto-bigint")
source = Path(backend["manifest_path"]).parent / "src/modular/safegcd.rs"
data = source.read_bytes()
if hashlib.sha256(data).hexdigest() != "adace005cb4aacfe06f4badb67a083776476cb20a012553fd9f28d345d3fabac":
    sys.exit("Review the changed SafeGCD implementation and its Lean and Kani models")
text = data.decode()
for prefix in ("const GCD_BATCH_SIZE:", "type Matrix =", "const fn iterations(", "const fn jump_step("):
    start = text.index(prefix)
    end = text.index("\n}", start) + 2 if "fn " in prefix else text.index("\n", start)
    print(text[start:end])
PY

# Keep Cargo's target selection identical in both passes. The second
# selects cmov's portable Rust implementation because Kani cannot model
# inline assembly. Do not apply the fallback to the arithmetic proofs.
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
# Stubs are local to generator digit recoding and Montgomery byte order.
# The arithmetic and external acceptance harnesses use the original code.
check_scalars() {
    cargo kani -Z stubbing --tests --lib --default-unwind 12 --jobs 2 \
        --output-format terse --harness "$1"
}
echo "Checking native scalar arithmetic, SafeGCD steps and generator recoding"
check_scalars scalar_proofs::
echo "Checking portable scalar parsing, byte order, equality, key validation and selection"
RUSTFLAGS=--cfg=miri check_scalars scalar_proofs::portable::
