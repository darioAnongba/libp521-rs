#!/usr/bin/env python3
"""Compare median costs of equivalent wallet API calls on one host."""

import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PIN = "848ce8e45789d1e3e310203b5d0944752354abce"


def output(cwd, *args):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def rust_bench():
    with tempfile.TemporaryDirectory(prefix="p521-bench-") as tmp:
        subprocess.run(
            ["cargo", "bench", "--locked", "--bench", "protocols", "--",
             "--noplot", "--sample-size", "30", "--warm-up-time", "1",
             "--measurement-time", "3"],
            cwd=ROOT, check=True, env={**os.environ, "CRITERION_HOME": tmp},
        )
        estimates = {}
        for path in Path(tmp).glob("*/new/benchmark.json"):
            name = json.loads(path.read_text())["full_id"]
            data = json.loads(path.with_name("estimates.json").read_text())
            estimates[name] = data["median"]["point_estimate"]
        return estimates


def go_bench(ref):
    run = subprocess.run(
        ["go", "test", "-run=^$", "-bench=.", "-cpu=1", "-count=5",
         "-benchtime=1s", ROOT / "interop/peer.go", ROOT / "interop/bench_test.go"],
        cwd=ref, check=True, env={**os.environ, "GOWORK": "off"},
        stdout=subprocess.PIPE, text=True,
    )
    print(run.stdout)
    samples = {}
    pattern = r"^BenchmarkProtocols/(\S+?)\s+\d+\s+([\d.]+) ns/op"
    for name, ns in re.findall(pattern, run.stdout, re.MULTILINE):
        samples.setdefault(name, []).append(float(ns))
    if any(len(values) != 5 for values in samples.values()):
        raise SystemExit("Incomplete Go benchmark samples")
    return {name: median(values) for name, values in samples.items()}


def main(ref):
    if (output(ref, "git", "rev-parse", "HEAD") != PIN or
            output(ref, "git", "status", "--porcelain", "--untracked-files=all")):
        raise SystemExit(f"Expected clean libp521 at {PIN}")
    print(output(ROOT, "rustc", "-V"), output(ref, "go", "version"), flush=True)
    rust = rust_bench()
    go = go_bench(ref)
    if not rust or rust.keys() != go.keys():
        raise SystemExit(f"Unmatched workloads: {rust.keys() ^ go.keys()}")
    print("| Operation | Rust µs | Go µs | Rust / Go |")
    print("| --- | ---: | ---: | ---: |")
    for name in sorted(rust):
        r, g = rust[name] / 1000, go[name] / 1000
        print(f"| {name} | {r:.2f} | {g:.2f} | {r / g:.2f}× |")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: scripts/compare.py /path/to/libp521")
    main(Path(sys.argv[1]).resolve())
