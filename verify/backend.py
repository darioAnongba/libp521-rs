"""Read the private arithmetic loops from the exact Cargo dependency."""

import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

REFERENCE = Path("interop/rustcrypto")

DIGESTS = {
    "mul": "f83f2b945e9ff140e3c786c047819fe1655a152e07eb7d67e62db2c868717aaa",
    "reduction": "807ddd99ec6d5e5507f2ff243e32d6379eb974f13e8e2c63cd26a6e3113255e4",
    "safegcd": "adace005cb4aacfe06f4badb67a083776476cb20a012553fd9f28d345d3fabac",
}


def backend():
    data = subprocess.check_output(["cargo", "metadata", "--locked", "--format-version", "1"], cwd=REFERENCE)
    package, = (p for p in json.loads(data)["packages"] if p["name"] == "crypto-bigint")
    root = Path(package["manifest_path"]).parent
    sources = {}
    for module, digest in DIGESTS.items():
        path = root / "src" / "modular" / (module + ".rs")
        source = path.read_bytes()
        if hashlib.sha256(source).hexdigest() != digest:
            sys.exit(f"Review {path.name} and its Lean and Rust checks before updating its digest")
        sources[module] = source.decode()
    return root, sources


def item(text, prefix):
    start = text.index(prefix)
    end = text.index("\n}", start) + 2 if "fn " in prefix else text.index("\n", start)
    return text[start:end]


def replace(text, old, new):
    if text.count(old) != 1:
        sys.exit(f"Expected one occurrence of {old!r}")
    return text.replace(old, new)


def row(text, start):
    return text[text.index(start):text.index("i += 1;")].rstrip()


def kani(tmp, sources):
    parts = ("const GCD_BATCH_SIZE:", "type Matrix =", "const fn iterations(", "const fn jump_step(")
    (tmp / "safegcd.rs").write_text("\n".join(item(sources["safegcd"], p) for p in parts))

    # Take one iteration of the outer loop with arbitrary input products.
    # Preserve the column loop, split carries and all in-place stores.
    mul = item(sources["mul"], "pub const fn montgomery_multiply_inner(")
    body = row(mul, "let axy")
    for j in ("0", "j"):
        body = replace(body, f"(xi.0 as WideWord) * (y[{j}].0 as WideWord)", f"xy[{j}]")
        body = replace(body, f"(u as WideWord) * (modulus[{j}].0 as WideWord)", f"um_products[{j}]")
    (tmp / "mul.rs").write_text("{\n" + body + "\nu\n}\n")

    retrieve = item(sources["reduction"], "pub const fn montgomery_retrieve_inner(")
    body = row(retrieve, "let u =")
    for j in ("0", "j"):
        body = replace(body, f"u.carrying_mul_add(modulus[{j}],", f"mac(products[{j}],")
    (tmp / "retrieve.rs").write_text("{\n" + body + "\nu\n}\n")


def instrument(module, name, observer, anchor, event):
    """Append a non-const copy with a callback. Leave every original function intact."""
    text = module.read_text()
    body = item(text, "const fn " + name)
    body = replace(body, "const fn " + name, "pub fn trace_" + name)
    body = replace(body, "\n)", f"\n    mut observe: impl FnMut({observer}),\n)")
    body = replace(body, anchor, f"{event}\n        {anchor}")
    module.write_text(text + "\n/// Test-only copy with an observation callback.\n" + body + "\n")
    with (module.parent.parent / "modular.rs").open("a") as exports:
        print(f"pub use {module.stem}::trace_{name};", file=exports)


def package(tmp, root, extra=""):
    # Cargo only sees the local override in this disposable package.
    shutil.copytree(root, tmp / "backend")
    modules = tmp / "backend/src/modular"
    manifest = (REFERENCE / "Cargo.toml").read_text()
    manifest += """
[patch.crates-io]
crypto-bigint = { path = "backend" }

""" + extra
    (tmp / "Cargo.toml").write_text(manifest)
    # A path dependency has no registry source or checksum. Preserve the
    # exact version and dependency graph in both temporary packages.
    lock = (REFERENCE / "Cargo.lock").read_text()
    start = lock.index('source = ', lock.index('name = "crypto-bigint"'))
    end = lock.index("dependencies = ", start)
    (tmp / "Cargo.lock").write_text(lock[:start] + lock[end:])
    return modules


def wide_helpers(text):
    # Split the private functions only at multiplication boundaries.
    # The Kani harnesses check widening_mul separately. Keep the complete
    # sign, subtraction, borrow and selection code inside crypto-bigint.
    def section(first, last):
        if text.count(first) != 1 or text.count(last) != 1:
            sys.exit(f"Ambiguous SafeGCD section {first} .. {last}")
        return text[text.index(first):text.index(last) + len(last)]

    combine = section("let odd_neg =", "(x, x_hi, sign)")
    factor = section("let mut mf =", "Uint::<S>::BITS - shift));")
    difference = section("(x, borrow) = x.borrowing_sub(&xa,", "x_sign = x_sign.xor(swap);")
    return """
#[doc(hidden)]
pub mod verified {
    use super::*;
    type U = Uint<9>;
    type H = Uint<1>;

    pub fn combine((mut x, mut x_hi): (U, H), x_neg: Choice,
                   (mut y, mut y_hi): (U, H), y_neg: Choice) -> (U, H, Choice) {
        """ + combine + """
    }

    pub fn factor(x: U, mi: H, shift: u32) -> H {
        const S: usize = 1;
        """ + factor + """
        mf
    }

    pub fn difference((mut x, mut x_hi): (U, H), mut x_sign: Choice,
                      (xa, xa_hi): (U, H)) -> (U, H, Choice) {
        let mut borrow;
        """ + difference + """
        (x, x_hi, x_sign)
    }

    pub fn reduce(x: U, carry: Limb, m: U) -> (U, Limb) {
        x.try_sub_with_carry(carry, &m)
    }

    pub fn normalize(x: U, sign: Choice, f_sign: Choice, m: U) -> U {
        SignedInt::from_uint_sign(x, sign).norm(f_sign, &m)
    }
}
"""


def wide(tmp, root):
    # Keep both helpers inside crypto-bigint so they use private Uint
    # fields and bitlen conversions without substituting any code.
    modules = package(tmp, root)
    module = modules / "safegcd.rs"
    text = module.read_text()
    with (modules.parent / "modular.rs").open("a") as exports:
        for name in ("conditional_negate_in_place_wide", "shr_in_place_wide"):
            prefix = "const fn " + name
            text = replace(text, prefix, "#[doc(hidden)]\npub " + prefix)
            print(f"pub use safegcd::{name};", file=exports)
        print("pub use safegcd::verified;", file=exports)
    module.write_text(text + wide_helpers(text))
    (tmp / "src").mkdir()
    shutil.copy("verify/wide.rs", tmp / "src/lib.rs")


def traces(tmp, root):
    modules = package(tmp, root, """[[example]]
name = "trace"
path = "trace.rs"
""")
    instrument(modules / "mul.rs", "montgomery_multiply_inner",
               "Word, &[Limb], WideWord", "i += 1;", "observe(u, out, meta_carry);")
    instrument(modules / "reduction.rs", "montgomery_retrieve_inner",
               "Limb, &[Limb]", "i += 1;", "observe(u, out);")
    instrument(modules / "safegcd.rs", "invert_odd_mod_precomp",
               "u32, i64, Matrix, [(bool, Uint<LIMBS>); 4]", "steps -= batch;",
               "observe(batch, delta, t, [f,g,d,e].map(|v| (v.sign.to_bool(), v.magnitude)));")

    shutil.copytree(REFERENCE / "src", tmp / "src")
    for name in ("README.md", "verify/trace.rs"):
        shutil.copy(name, tmp)


if __name__ == "__main__":
    root, sources = backend()
    if sys.argv[1] == "kani":
        kani(Path(sys.argv[2]), sources)
    elif sys.argv[1] == "wide":
        wide(Path(sys.argv[2]), root)
    elif sys.argv[1] == "traces":
        traces(Path(sys.argv[2]), root)
    else:
        sys.exit("usage: backend.py (kani|wide|traces) TEMP_DIR")
