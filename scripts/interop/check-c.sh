#!/bin/sh
# Bidirectional cross-verification between secp521r1 (Rust) and
# rbitcoin-org/libsecp521r1 (C reference at 56913fb391).
set -eu
script_dir=$(cd "$(dirname "$0")" && pwd)
c_repo_url="https://github.com/rbitcoin-org/libsecp521r1.git"
c_sha="56913fb3918f76b78fba62f985042bd6512042ce"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/secp521r1-c-interop.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT

if [ "${1:-}" != "" ]; then
    c_dir="$1"
else
    c_dir="$tmp/libsecp521r1"
    git init -q "$c_dir"
    git -C "$c_dir" fetch -q --depth 1 "$c_repo_url" "$c_sha"
    git -C "$c_dir" checkout -q FETCH_HEAD
fi

make -C "$c_dir/p521" B="$tmp/p521-build" "$tmp/p521-build/libsecp521r1.a" >/dev/null
cc -O2 -Wall -Wextra -I"$c_dir/p521/include" \
    "$script_dir/c_harness.c" "$tmp/p521-build/libsecp521r1.a" \
    -o "$tmp/c_harness"

driver=$("$script_dir/build-driver.sh" "$tmp")
"$tmp/c_harness" --export "$tmp/c_vectors.txt"

python3 - "$driver" "$tmp/c_vectors.txt" "$tmp/rust_sigs.txt" <<'PY'
import subprocess, sys

driver_bin, c_vec_path, rust_out_path = sys.argv[1:4]
proc = subprocess.Popen([driver_bin], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

def cmd(line: str) -> str:
    proc.stdin.write(line + "\n")
    proc.stdin.flush()
    out = proc.stdout.readline().strip()
    if not out:
        raise RuntimeError("driver exited unexpectedly")
    return out

rows = [line.strip().split() for line in open(c_vec_path) if line.strip()]
assert len(rows) == 64, f"expected 64 C rows, got {len(rows)}"

batch_xsha = []
with open(rust_out_path, "w") as out_f:
    for idx, (sk, pk, aux, msg, sig_xsha, sig_cshake, sig_shake) in enumerate(rows):
        for xof, expected_sig in [
            ("xSHA256", sig_xsha),
            ("cSHAKE128", sig_cshake),
            ("SHAKE128", sig_shake),
        ]:
            res = cmd(f"sign {xof} {sk} {aux} {msg}").split()
            assert res[0] == "OK", f"Rust sign failed ({xof}, #{idx}): {res}"
            assert res[1] == pk, f"pk mismatch at #{idx}"
            assert res[2] == expected_sig, f"sig mismatch ({xof}, #{idx})"
            assert cmd(f"verify {pk} {msg} {expected_sig}") == "OK", (
                f"Rust verify failed on C sig ({xof}, #{idx})"
            )
        out_f.write(f"{pk} {msg} {sig_xsha}\n")
        batch_xsha.append((pk, msg, sig_xsha))

# Verify full Batch-64 in Rust and confirm single-bit mutation is rejected.
proc.stdin.write(f"batch {len(batch_xsha)}\n")
for pk, msg, sig in batch_xsha:
    proc.stdin.write(f"{pk} {msg} {sig}\n")
proc.stdin.flush()
assert proc.stdout.readline().strip() == "OK", "Rust Batch-64 failed on C signatures"

pk_last, msg_last, sig_last = batch_xsha[-1]
bad_sig = bytearray.fromhex(sig_last)
bad_sig[-1] ^= 1
bad_hex = bad_sig.hex()
assert not cmd(f"verify {pk_last} {msg_last} {bad_hex}").startswith("OK")
proc.stdin.write(f"batch {len(batch_xsha)}\n")
for pk, msg, sig in batch_xsha[:-1]:
    proc.stdin.write(f"{pk} {msg} {sig}\n")
proc.stdin.write(f"{pk_last} {msg_last} {bad_hex}\n")
proc.stdin.flush()
assert not proc.stdout.readline().strip().startswith("OK")

proc.stdin.write("quit\n")
proc.stdin.flush()
proc.wait(timeout=10)
PY

"$tmp/c_harness" --verify "$tmp/rust_sigs.txt"
echo "C libsecp521r1 interop OK: 64 keys x (xSHA256, cSHAKE128, SHAKE128) + bidirectional Batch-64 + negative checks."
