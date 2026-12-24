#!/usr/bin/env python3
"""Compare draft 4 Rust and C wallet calls, optionally including Go on the same host."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
from statistics import median
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
GO_PIN = "e364d0ebb30a5dd95b92aaf2c6e1d36c87671b14"
PIN = "97dcedb26a5000517dc387377a9b2e845e0317d5"
PAIRED = {
    "schnorr/sign+self-verify", "schnorr/verify", "adaptor/pre-sign", "musig2/two-party-round",
    "hd/node-normal-private", "hd/node-hardened-private", "hd/node-normal-public",
    "hd/cold-private", "hd/path-5", "hd/siblings-100",
}
THREE_WAY = PAIRED | {"batch/verify-8"}


def output(cwd, *args):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def check_pin(ref, pin):
    if (output(ref, "git", "rev-parse", "HEAD") != pin or
            output(ref, "git", "status", "--porcelain", "--untracked-files=all")):
        raise SystemExit(f"Expected clean checkout of {ref} at {pin}")


def build_go(ref, tmp, env):
    # Go permits the upstream hd/id helper only inside its module.
    # Work on a disposable copy and leave the pinned checkout untouched.
    module = tmp / "go"
    shutil.copytree(ref, module, ignore=shutil.ignore_patterns(".git"))
    bench = module / "walletbench"
    bench.mkdir()
    for name in ("peer.go", "bench_test.go", "wallet_test.go"):
        shutil.copy(ROOT / "interop" / name, bench)
    binary = tmp / "go-wallet"
    env["GOWORK"] = "off"
    env["P521_GO_RECORD"] = str(tmp / "wallet.bin")
    subprocess.run(["go", "test", "-c", "-o", binary, "./walletbench"],
                   cwd=module, env=env, check=True)
    subprocess.run([binary, "-test.run=^TestWallet$"], cwd=tmp, env=env, check=True)
    return binary


def go_samples(binary, env, test=False):
    count = 1 if test else 3
    duration = "1x" if test else "1s"
    run = subprocess.run([binary, "-test.run=^$", "-test.bench=^BenchmarkWallet$",
                          "-test.cpu=1", f"-test.count={count}", f"-test.benchtime={duration}"],
                         cwd=binary.parent, env=env, text=True, stdout=subprocess.PIPE)
    print(run.stdout, flush=True)
    run.check_returncode()
    rows = {}
    pattern = r"^BenchmarkWallet/(\S+)\s+\d+\s+([\d.]+) ns/op"
    for name, ns in re.findall(pattern, run.stdout, re.MULTILINE):
        rows.setdefault(name, []).append(float(ns) / 1000)
    if rows.keys() != THREE_WAY or any(len(v) != count for v in rows.values()):
        raise SystemExit("Incomplete Go samples")
    return rows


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
    for name in ("src", "benches", "vendor", "interop/fastp", "interop/rustcrypto"):
        shutil.copytree(ROOT / name, tmp / name, ignore=shutil.ignore_patterns("target", "__pycache__"))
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


def samples(home, go=None):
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
    if go is not None and rows.keys() != go.keys():
        raise SystemExit(f"Unmatched workloads: {rows.keys() ^ go.keys()}")
    if rows.keys() != (THREE_WAY if go is not None else PAIRED):
        raise SystemExit(f"Incomplete Criterion results in {home}")
    for name, results in rows.items():
        expected = {"rust", "c"} if name.startswith("hd/") else {"rust", "prepared", "c"}
        if go is not None and name == "batch/verify-8":
            expected = {"rust"}
        if set(results) != expected:
            raise SystemExit(f"Incomplete samples for {name} in {home}")
        if go is not None:
            results["go"] = go[name]
    return rows


def report(first, second):
    if first.keys() != second.keys():
        raise SystemExit("Workloads changed between passes")
    if "batch/verify-8" in first:
        print("| Operation | Go µs | C µs | Rust µs | Prepared Rust µs |")
        print("| --- | ---: | ---: | ---: | ---: |")
        for name in sorted(first):
            values = [f"{median(first[name][k] + second[name][k]):.2f}" if k in first[name] else "—"
                      for k in ("go", "c", "rust", "prepared")]
            print(f"| {name} | " + " | ".join(values) + " |")
        return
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
    parser.add_argument("--go", type=Path, help="include a clean draft 4 libp521 checkout")
    parser.add_argument("--test", action="store_true", help="check outputs and run each call once")
    args = parser.parse_args()
    ref = args.reference.resolve()
    check_pin(ref, PIN)
    if args.go:
        args.go = args.go.resolve()
        check_pin(args.go, GO_PIN)
        print(output(args.go, "go", "version"), flush=True)
    print(output(ROOT, "rustc", "-V"), output(ROOT, "cc", "--version").splitlines()[0], flush=True)
    with tempfile.TemporaryDirectory(prefix="p521-c-") as work:
        tmp = Path(work)
        binary = build(ref, tmp)
        env = os.environ.copy()
        env.pop("P521_C_FIRST", None)
        env.pop("P521_GO_RECORD", None)
        go = build_go(args.go, tmp, env) if args.go else None
        if args.test or go:
            # Match deterministic bytes and check the joint signatures
            # before sampling any of the implementations.
            subprocess.run([binary, "--test"], cwd=tmp, check=True, env=env)
        if args.test:
            if go:
                go_samples(go, env, test=True)
            return
        before = go_samples(go, env) if go else None
        options = ["--bench", "--noplot", "--sample-size", "30",
                   "--warm-up-time", "1", "--measurement-time", "3"]
        for name in ("rust-first", "c-first"):
            env["CRITERION_HOME"] = str(tmp / name)
            subprocess.run([binary, *options], cwd=tmp, check=True, env=env)
            env["P521_C_FIRST"] = "1"
        after = go_samples(go, env) if go else None
        report(samples(tmp / "rust-first", before), samples(tmp / "c-first", after))


if __name__ == "__main__":
    main()
