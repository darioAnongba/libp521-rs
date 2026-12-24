"""Link and execute the exported wallet without a standard library or host imports."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from rustlibs import libraries

ROOT = Path(__file__).resolve().parents[1]
TARGET = "wasm32-unknown-unknown"


def array(value):
    # A byte literal from a public hex field. Never embed raw CSV text.
    return "&" + str(list(bytes.fromhex(value)))


def fixtures(bips, dest):
    with (bips / "bip-p521-schnorr/test-vectors.csv").open(newline="", encoding="utf8") as f:
        rows = list(csv.DictReader(f))
    hd = (ROOT / "tests/hd-public.txt").read_text(encoding="ascii").splitlines()
    # Fixed Rust array sizes catch missing rows.
    with dest.open("w", encoding="ascii") as f:
        print("const CASES: [Item; 23] = [", file=f)
        for row in rows:
            print("Item { public: %s, message: %s, signature: %s }," %
                  tuple(array(row[k]) for k in ("public key", "message", "signature")), file=f)
        print("]; const EXPECTED: [bool; 23] = [", file=f)
        for row in rows:
            print({"TRUE": "true,", "FALSE": "false,"}[row["verification result"]], file=f)
        print("]; const NODES: [&[u8; 146]; 4] = [", file=f)
        for line in hd:
            name, data = line.split()
            if name.endswith(".public"):
                print(array(data) + ",", file=f)
        print("]; const SIGNERS: [(&[u8; 66], &[u8; 32]); 5] = [", file=f)
        for row in rows:
            if row["secret key"]:
                print("(%s, %s)," % (array(row["secret key"]), array(row["aux_rand"])), file=f)
        print("];", file=f)
        for fixture, field, symbol in (("session", "combined", "COMBINED"),
                                        ("adaptor", "even.signature", "ADAPTED")):
            lines = (ROOT / f"tests/{fixture}.txt").read_text(encoding="ascii").splitlines()
            data = dict(line.split() for line in lines)[field]
            print(f"const {symbol}: &[u8; 132] = {array(data)};", file=f)


def check(bips, temp):
    data = temp / "public.rs"
    fixtures(bips, data)
    deps = libraries(ROOT, ("hashstone_fastp",), "--no-default-features",
                     "--target", TARGET, "--target-dir", temp)
    wasm = temp / "check.wasm"
    subprocess.run(["rustc", "--edition=2024", "--target", TARGET, "-O", "-Dwarnings",
                    *deps,
                    "checks/wasm.rs", "-o", wasm],
                   env=dict(os.environ, PUBLIC_CASES=str(data)), cwd=ROOT, check=True)
    subprocess.run(["node", "-e", """
        const assert = require('node:assert/strict');
        const mod = new WebAssembly.Module(require('node:fs').readFileSync(process.argv[1]));
        assert.deepEqual(WebAssembly.Module.imports(mod), []);
        assert.equal(new WebAssembly.Instance(mod).exports.check(), 23);
        console.log('no_std WebAssembly passed with zero host imports, 23 draft vectors, signing, HD, adaptor signatures and MuSig2');
    """, wasm], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]), Path(tmp).resolve())
