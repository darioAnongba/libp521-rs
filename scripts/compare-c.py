#!/usr/bin/env python3
"""Compare draft 4 with a pinned C library in the same Criterion binary."""

import argparse
import json
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PIN = "97dcedb26a5000517dc387377a9b2e845e0317d5"


def output(cwd, *args):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def build(ref, tmp):
    # Keep the native linkage out of the crate's manifest and normal builds.
    src = ref / "p521"
    archive = tmp / "libsecp521r1.a"
    obj = tmp / "wallet.o"
    subprocess.run(["make", "-C", src, f"B={tmp}", "CC=cc", "CFLAGS=-O2", archive],
                   check=True)
    subprocess.run(["cc", "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                    "-I", src / "include", "-c", ROOT / "interop/c/wallet.c", "-o", obj],
                   check=True)
    for name in ("src", "benches"):
        shutil.copytree(ROOT / name, tmp / name)
    for name in ("Cargo.lock", "README.md", "interop/c/bench.rs"):
        shutil.copy(ROOT / name, tmp)
    manifest = (ROOT / "Cargo.toml").read_text()
    (tmp / "Cargo.toml").write_text(manifest + """
[[bench]]
name = "compare_c"
path = "bench.rs"
harness = false
""")
    messages = output(tmp, "cargo", "rustc", "--locked", "--profile", "bench",
                      "--bench", "compare_c", "--message-format=json-render-diagnostics",
                      "--", "-C", f"link-arg={obj}", "-C", f"link-arg={archive}")
    binaries = [m["executable"] for m in map(json.loads, messages.splitlines())
                if m.get("executable") and m["target"]["name"] == "compare_c"]
    binary, = binaries
    return binary


def samples(home):
    rows = {}
    for path in home.glob("*/*/new/benchmark.json"):
        meta = json.loads(path.read_text())
        op, lang = meta["group_id"], meta["function_id"]
        data = json.loads(path.with_name("sample.json").read_text())
        if len(data["times"]) != 30 or len(data["iters"]) != 30:
            raise SystemExit(f"Incomplete samples for {op}/{lang}")
        rows.setdefault(op, {})[lang] = [
            ns / iters / 1000 for ns, iters in zip(data["times"], data["iters"])
        ]
    if len(rows) != 7:
        raise SystemExit(f"Incomplete Criterion results in {home}")
    for name, results in rows.items():
        expected = {"rust", "c"} if name.startswith("hd/") else {"rust", "prepared", "c"}
        if set(results) != expected:
            raise SystemExit(f"Incomplete samples for {name} in {home}")
    return rows


def report(first, second):
    if first.keys() != second.keys():
        raise SystemExit("Workloads changed between passes")
    print("| Operation | Rust µs | Prepared µs | C µs | Rust / C | Prepared / C |")
    print("| --- | ---: | ---: | ---: | ---: | ---: |")
    for name in sorted(first):
        times = {lang: median(data + second[name][lang]) for lang, data in first[name].items()}
        r, c = times["rust"], times["c"]
        p = times.get("prepared")
        prepared = f"{p:.2f}" if p is not None else "—"
        ratio = f"{p / c:.2f}×" if p is not None else "—"
        print(f"| {name} | {r:.2f} | {prepared} | {c:.2f} | {r / c:.2f}× | {ratio} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path, help="clean libsecp521r1 checkout")
    parser.add_argument("--test", action="store_true", help="check outputs and run each call once")
    args = parser.parse_args()
    ref = args.reference.resolve()
    if (output(ref, "git", "rev-parse", "HEAD") != PIN or
            output(ref, "git", "status", "--porcelain", "--untracked-files=all")):
        raise SystemExit(f"Expected clean libsecp521r1 at {PIN}")
    print(output(ROOT, "rustc", "-V"), output(ROOT, "cc", "--version").splitlines()[0], flush=True)
    with tempfile.TemporaryDirectory(prefix="p521-c-") as work:
        tmp = Path(work)
        binary = build(ref, tmp)
        env = os.environ.copy()
        env.pop("P521_C_FIRST", None)
        if args.test:
            subprocess.run([binary, "--test"], cwd=tmp, check=True, env=env)
            return
        options = ["--bench", "--noplot", "--sample-size", "30",
                   "--warm-up-time", "1", "--measurement-time", "3"]
        for name in ("rust-first", "c-first"):
            env["CRITERION_HOME"] = str(tmp / name)
            subprocess.run([binary, *options], cwd=tmp, check=True, env=env)
            env["P521_C_FIRST"] = "1"
        report(samples(tmp / "rust-first"), samples(tmp / "c-first"))


if __name__ == "__main__":
    main()
