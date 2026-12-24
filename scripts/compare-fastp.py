#!/usr/bin/env python3
"""Compare v4 wallet operations and BIP340 verification with synthetic fixtures."""

import argparse
import csv
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ADAPTER = ROOT / "interop/fastp"
NOTES = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
CORE = "50004e9dcfe7e6350e0bea4981dc7e67b986c1a2"
BIPS = "621d3bb8e3ccf8643a1313177a997361cb538d52"


def run(*command, cwd, **kwargs):
    return subprocess.run(command, cwd=cwd, check=True, text=True, **kwargs)


def check(repo, expected, *paths):
    # Allow a local test-only follow-up if the measured sources are unchanged.
    run("git", "merge-base", "--is-ancestor", expected, "HEAD", cwd=repo)
    run("git", "diff", "--exit-code", expected, "--", *paths, cwd=repo, stdout=sys.stderr)
    extra = run("git", "ls-files", "--others", "--exclude-standard", "--", *paths,
                cwd=repo, capture_output=True).stdout
    if extra:
        raise SystemExit(f"{repo}: untracked inputs: {extra}")


def check_vendor(small):
    # Compare the complete file sets, including the joined AArch64 source.
    vendor = ROOT / "vendor/fastp"

    def inputs(root):
        return {p.relative_to(root) for d in ("rust/src", "asm")
                for p in (root / d).rglob("*") if p.is_file()} | {Path("LICENSE-MIT")}

    if inputs(small) != inputs(vendor):
        raise SystemExit("vendored fastp file list differs from the pinned notes")
    for name in inputs(small):
        data = (small / name).read_bytes()
        if name == Path("rust/src/public.rs"):
            for bridge in ("public_tweak.rs", "private_scalar.rs"):
                data += f'\ninclude!("../../../../interop/fastp/{bridge}");\n'.encode()
        if data != (vendor / name).read_bytes():
            raise SystemExit(f"vendored fastp differs from the pinned notes in {name}")


def prepare(notes, temp):
    # Export only the pinned sources. Local generated assembly must not leak in.
    code = "notes/000002-fast-p521-p384/code"
    check(notes, NOTES, f"{code}/small", f"{code}/parts", "LICENSE-MIT")
    adapter = temp / "adapter"
    shutil.copytree(ADAPTER, adapter, ignore=shutil.ignore_patterns("target", "upstream", "bench", "__pycache__"))
    shutil.copy(ROOT / "LICENSE", adapter)
    # Synthetic Lean fixtures checked by check-reference.sh against v4.
    hd = (ROOT / "tests/vectors/hd.txt").read_text(encoding="ascii").splitlines()
    public = [line for line in hd if line.split()[0].endswith((".public", ".id"))]
    (adapter / "tests/hd-public.txt").write_text("\n".join(public) + "\n", encoding="ascii")
    private = [line for line in hd if line.split()[0].endswith(".private")]
    (adapter / "tests/hd-private.txt").write_text("\n".join(private) + "\n", encoding="ascii")
    for name in ("adaptor", "session", "preprocess", "tweaked"):
        shutil.copy(ROOT / f"tests/vectors/{name}.txt", adapter / "tests")
    archive = temp / "fastp.tar"
    run("git", "archive", "-o", archive, f"{NOTES}:{code}", "small/Cargo.toml",
        "small/README.md", "small/rust", "small/asm", "parts", cwd=notes)
    run("tar", "-xf", archive, cwd=temp)
    small = temp / "small"
    run("sh", "../parts/join.sh", cwd=small)
    shutil.copy(notes / "LICENSE-MIT", small)
    check_vendor(small)
    # The independent export has to contain its own bridges.
    with (small / "rust/src/public.rs").open("a", encoding="utf8") as module:
        for name in ("public_tweak.rs", "private_scalar.rs"):
            (adapter / name).rename(small / "rust/src" / name)
            module.write(f'\ninclude!("{name}");\n')
    small.rename(adapter / "upstream")
    return adapter


def compare(args, temp):
    adapter = prepare(args.notes, temp)
    if args.standalone:
        shutil.copytree(adapter, args.standalone)
        return
    check(args.core, CORE, "src/secp521r1", "src/secp256k1")
    check(args.bips, BIPS, "bip-p521-schnorr/test-vectors.csv")
    cc = os.environ.get("CC", "cc")
    print(platform.platform(), file=sys.stderr)
    for tool in (cc, "rustc", "cargo"):
        print(run(tool, "--version", cwd=temp, capture_output=True).stdout.splitlines()[0], file=sys.stderr)
    target = temp / "target"
    os.environ["CARGO_TARGET_DIR"] = str(target)
    run("cargo", "test", "--release", "--locked", cwd=adapter, stdout=sys.stderr)
    sys.path.insert(0, str(adapter / "checks"))
    from rustlibs import libraries
    deps = libraries(adapter, ("hashstone_fastp", "fastp", "tiny_keccak"))
    # Use the independent reference even after the main wallet switches.
    baseline = libraries(ROOT / "interop/rustcrypto", ("p521_reference", "getrandom"))
    deps.extend(arg.replace("p521_reference=", "p521_bitcoin=") for arg in baseline)

    # Use Core's own BIP340 implementation and the Hashstone C verifier.
    secp = args.core / "src/secp256k1"
    p521 = args.core / "src/secp521r1/p521"
    lib = temp / "c/libsecp521r1.a"
    run("make", f"B={lib.parent}", f"CC={cc}", "CFLAGS=-O3", lib, cwd=p521, stdout=sys.stderr)
    flags = ["-O3", "-DENABLE_MODULE_EXTRAKEYS", "-DENABLE_MODULE_SCHNORRSIG",
             "-I", secp / "include", "-I", secp / "src", "-I", p521 / "include"]
    if platform.machine() in ("x86_64", "amd64"):
        flags.append("-DUSE_ASM_X86_64")
    objects = []
    for source in (secp / "src/secp256k1.c", secp / "src/precomputed_ecmult.c",
                   secp / "src/precomputed_ecmult_gen.c", ADAPTER / "bench/reference.c"):
        obj = temp / (source.stem + ".o")
        run(cc, *flags, "-c", source, "-o", obj, cwd=temp)
        objects.extend(("-C", f"link-arg={obj}"))
    program = temp / "compare"
    run("rustc", "--edition=2024", "-C", "opt-level=3", ADAPTER / "bench/main.rs",
        *deps, *objects, "-C", f"link-arg={lib}", "-o", program, cwd=temp)

    with (args.bips / "bip-p521-schnorr/test-vectors.csv").open(encoding="utf8", newline="") as f:
        fields = ("public key", "message", "signature", "verification result", "secret key", "aux_rand")
        data = "".join(",".join(row[field] for field in fields)
                       + "\n" for row in csv.DictReader(f))
    if args.report:
        for mode in ([], ["--stages"], ["--children"], ["--private"], ["--protocols"]):
            report = run(program, *mode, cwd=temp, input=data, stdout=subprocess.PIPE).stdout
            sys.stdout.write(report)
            summarize(report, mode)
        return
    mode = [f"--{key}" for key in ("test", "stages", "children", "private", "protocols") if getattr(args, key)]
    report = run(program, *mode, cwd=temp, input=data, stdout=subprocess.PIPE).stdout
    if args.test:
        return
    sys.stdout.write(report)
    summarize(report, mode)


def summarize(report, mode):
    rows = list(csv.DictReader(report.splitlines()))

    def ratio(a, b):
        return statistics.median(float(row[a]) / float(row[b]) for row in rows)

    if "--private" in mode or "--protocols" in mode:
        cases = (("roster", "musig", "pre_sign", "pre_verify", "adapt", "extract")
                 if "--protocols" in mode else ("sign", "reuse", "normal", "hardened", "path"))
        for case in cases:
            old, new = f"rust_{case}_ns", f"fastp_{case}_ns"
            baseline = statistics.median(float(row[old]) for row in rows)
            fast = statistics.median(float(row[new]) for row in rows)
            print(f"{case}: RustCrypto {baseline:.1f} ns, fastp {fast:.1f} ns, "
                  f"paired speedup {ratio(old, new):.3f}x", file=sys.stderr)
        return
    if "--children" in mode:
        for name in ("rust_child_ns", "fastp_child_ns"):
            median = statistics.median(float(row[name]) for row in rows)
            print(f"{name}: median {median:.1f} ns per child", file=sys.stderr)
        print(f"public HD speedup {ratio('rust_child_ns', 'fastp_child_ns'):.3f}x", file=sys.stderr)
        return
    if "--stages" in mode:
        for name in list(rows[0])[1:]:
            median = statistics.median(float(row[name]) for row in rows)
            suffix = ""
            if name in ("single_ns", "eight_ns"):
                relative = statistics.median(float(row[name]) / float(row["bip340_ns"]) for row in rows)
                suffix = f", paired BIP340 ratio {relative:.3f}x"
            print(f"{name}: median {median:.1f} ns per signature{suffix}", file=sys.stderr)
        return
    print(f"single verification speedup {ratio('rust_v4_ns', 'fastp_v4_ns'):.3f}x", file=sys.stderr)
    for name in ("bip340_ns", "core_p521_ns", "rust_v4_ns", "fastp_v4_ns"):
        times = [float(row[name]) for row in rows]
        ratios = [t / float(row["bip340_ns"]) for t, row in zip(times, rows)]
        print(f"{name}: median {statistics.median(times):.1f} ns, paired BIP340 ratio "
              f"{statistics.median(ratios):.3f}x [{min(ratios):.3f}, {max(ratios):.3f}]", file=sys.stderr)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("notes", type=Path)
    parser.add_argument("core", type=Path, nargs="?")
    parser.add_argument("bips", type=Path, nargs="?")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--stages", action="store_true", help="profile fastp verification stages")
    mode.add_argument("--children", action="store_true", help="derive 100 public HD siblings")
    mode.add_argument("--protocols", action="store_true", help="measure MuSig2 and adaptor signatures")
    mode.add_argument("--private", action="store_true", help="measure signing and private HD derivation")
    mode.add_argument("--report", action="store_true", help="run all comparisons on one build")
    mode.add_argument("--standalone", type=Path, help="export the no_std wallet into a new directory")
    mode.add_argument("--test", action="store_true", help="only check correctness")
    args = parser.parse_args()
    if args.standalone:
        if args.core or args.bips or args.test:
            parser.error("--standalone expects only a notes checkout and a destination")
    elif not args.core or not args.bips:
        parser.error("comparison requires notes, core and bips checkouts")
    else:
        args.core = args.core.resolve()
    with tempfile.TemporaryDirectory(prefix="fastp-") as name:
        compare(args, Path(name))
