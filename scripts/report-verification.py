"""Report per-call medians from a fresh Criterion verification run."""

import json
from pathlib import Path
from statistics import median
import sys


def report(home):
    rows = {}
    for path in home.glob("**/new/benchmark.json"):
        name = json.loads(path.read_text())["full_id"]
        data = json.loads(path.with_name("sample.json").read_text())
        if name in rows or len(data["times"]) != 30 or len(data["iters"]) != 30:
            raise SystemExit(f"Expected one set of 30 samples for {name}")
        rows[name] = median(ns / count / 1000 for ns, count in zip(data["times"], data["iters"]))
    if len(rows) != 15:
        raise SystemExit("Expected 15 verification workloads in a fresh Criterion directory")
    print("| Operation | Median µs |")
    print("| --- | ---: |")
    for name, time in sorted(rows.items()):
        print(f"| {name} | {time:.2f} |")


if __name__ == "__main__":
    report(Path(sys.argv[1]))
