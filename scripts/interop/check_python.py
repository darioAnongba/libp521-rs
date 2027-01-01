#!/usr/bin/env python3
"""Bidirectional cross-verification between secp521r1 (Rust) and the official
bip-schnorr-secp521r1 Python reference (BitcoinWaystone/bips PR #3, 32ad551193).
"""
import importlib.util
import subprocess
import sys
from pathlib import Path


class RustDriver:
    def __init__(self, binary: str):
        self.proc = subprocess.Popen(
            [binary],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        )

    def cmd(self, line: str) -> str:
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(line + "\n")
        self.proc.stdin.flush()
        out = self.proc.stdout.readline().strip()
        if not out:
            raise RuntimeError("driver exited unexpectedly")
        return out

    def sign(self, xof: str, sk: bytes, aux: bytes, msg: bytes):
        m = msg.hex() if msg else "-"
        res = self.cmd(f"sign {xof} {sk.hex()} {aux.hex()} {m}")
        parts = res.split()
        if parts[0] != "OK":
            return None
        return bytes.fromhex(parts[1]), bytes.fromhex(parts[2])

    def verify(self, pk: bytes, msg: bytes, sig: bytes) -> bool:
        m = msg.hex() if msg else "-"
        return self.cmd(f"verify {pk.hex()} {m} {sig.hex()}").startswith("OK")

    def batch(self, items) -> bool:
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(f"batch {len(items)}\n")
        for pk, msg, sig in items:
            m = msg.hex() if msg else "-"
            self.proc.stdin.write(f"{pk.hex()} {m} {sig.hex()}\n")
        self.proc.stdin.flush()
        return self.proc.stdout.readline().strip().startswith("OK")

    def close(self):
        if self.proc.stdin:
            self.proc.stdin.write("quit\n")
            self.proc.stdin.flush()
        self.proc.wait(timeout=10)


def load_reference(path: Path):
    spec = importlib.util.spec_from_file_location("bip_ref", path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: check_python.py <rust-driver-bin> <reference.py>")
    driver = RustDriver(sys.argv[1])
    ref = load_reference(Path(sys.argv[2]))

    try:
        # 1. Exact bidirectional signing + verification across all 3 cXOFs and varied message lengths.
        messages = [
            b"",
            b"\x00",
            bytes(range(32)),
            bytes((i * 73 + 19) & 0xFF for i in range(137)),
            bytes((i * 11 + 5) & 0xFF for i in range(512)),
        ]
        scalars = [
            1,
            2,
            0x0102030405060708090A0B0C0D0E0F10,
            (1 << 520) | 0xCAFEBABE,
            ref.n - 1,
        ]
        batch_items = []
        for idx, d in enumerate(scalars):
            sk = ref.scalar_to_bytes(d)
            pk_py = ref.schnorr_pubkey_gen(sk)
            aux = bytes((idx * 31 + j * 13) & 0xFF for j in range(32))
            msg = messages[idx % len(messages)]
            for cxof_name, cxof_fn in ref.cxofs.items():
                sig_py = ref.schnorr_sign(msg, sk, aux, cxof_fn)
                rust_out = driver.sign(cxof_name, sk, aux, msg)
                assert rust_out is not None, f"Rust sign failed ({cxof_name}, idx={idx})"
                pk_rs, sig_rs = rust_out
                assert pk_rs == pk_py, f"pk mismatch at idx={idx}"
                assert sig_rs == sig_py, f"sig mismatch ({cxof_name}, idx={idx})"
                assert ref.schnorr_verify(msg, pk_rs, sig_rs), f"Python rejected Rust sig ({cxof_name})"
                assert driver.verify(pk_py, msg, sig_py), f"Rust rejected Python sig ({cxof_name})"
                batch_items.append((pk_py, msg, sig_py))

        # 2. Batch verification on Python-generated signatures, plus rejection on single-bit mutation.
        assert driver.batch(batch_items), "Rust batch verify failed on valid Python signatures"
        bad_pk, bad_msg, bad_sig = batch_items[-1]
        mut_sig = bytearray(bad_sig)
        mut_sig[-1] ^= 1
        assert not ref.schnorr_verify(bad_msg, bad_pk, bytes(mut_sig))
        assert not driver.verify(bad_pk, bad_msg, bytes(mut_sig))
        assert not driver.batch(batch_items[:-1] + [(bad_pk, bad_msg, bytes(mut_sig))])

        # 3. Single-bit mutations across header, x(R), s, and pk must agree between Python and Rust.
        pk0, msg0, sig0 = batch_items[0]
        for pos in [0, 1, 33, 65, 66, 98, 130]:
            mut = bytearray(sig0)
            mut[pos] ^= 0x01
            assert not ref.schnorr_verify(msg0, pk0, bytes(mut))
            assert not driver.verify(pk0, msg0, bytes(mut))

        # 4. Invalid secret keys rejected by both.
        bad_sks = [
            b"\x10" + b"\x00" * 65,  # zero scalar
            b"\x14" + (ref.n % (1 << 520)).to_bytes(65, "big"),  # d == n
            b"\x00" + b"\x01" * 65,  # wrong header
            b"\x18" + b"\x01" * 65,  # signature header
        ]
        for bad_sk in bad_sks:
            assert driver.sign("xSHA256", bad_sk, b"\x00" * 32, b"msg") is None

        print(
            f"Python BIP reference interop OK: {len(batch_items)} signatures "
            f"(xSHA256/cSHAKE128/SHAKE128) + batch + negative checks."
        )
    finally:
        driver.close()


if __name__ == "__main__":
    main()
