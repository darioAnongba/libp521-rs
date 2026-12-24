"""Measure the portable thumbv7em build on an emulated Cortex-M4 with 512 KiB SRAM."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from elftools.elf.elffile import ELFFile
from unicorn import Uc, UC_ARCH_ARM, UC_MODE_MCLASS, UC_MODE_THUMB, UC_HOOK_CODE, UC_PROT_READ, UC_PROT_EXEC
from unicorn.arm_const import UC_CPU_ARM_CORTEX_M4, UC_ARM_REG_R0, UC_ARM_REG_SP

from rustlibs import libraries
from wasm import fixtures, ROOT

TARGET = "thumbv7em-none-eabi"
FLASH, RAM, CAP = 0x08000000, 0x20000000, 512 * 1024


def build(bips, tmp):
    data = tmp / "public.rs"
    fixtures(bips, data)
    deps = libraries(ROOT, ("hashstone_fastp",), "--no-default-features",
                     "--target", TARGET, "--target-dir", tmp)
    linker = tmp / "link.ld"
    linker.write_text("""
        ENTRY(check)
        SECTIONS {
          . = 0x08000000;
          .text : { *(.text .text.*) }
          .rodata : { *(.rodata .rodata.*) }
          /DISCARD/ : { *(.ARM.exidx*) }
        }
    """, encoding="ascii")
    out = tmp / "cortex.elf"
    subprocess.run(["rustc", "--edition=2024", "--target", TARGET, "-O", "-Dwarnings",
                    "-C", f"link-arg=-T{linker}", *deps,
                    "checks/cortex.rs", "-o", out], cwd=ROOT, check=True,
                   env=dict(os.environ, PUBLIC_CASES=str(data)))
    return out


def measure(path):
    uc = Uc(UC_ARCH_ARM, UC_MODE_THUMB | UC_MODE_MCLASS)
    uc.ctl_set_cpu_model(UC_CPU_ARM_CORTEX_M4)
    uc.mem_map(FLASH, CAP, UC_PROT_READ | UC_PROT_EXEC)
    uc.mem_map(RAM, CAP)
    uc.mem_write(RAM, bytes([0xa5]) * CAP)
    uc.reg_write(UC_ARM_REG_SP, RAM + CAP)
    with path.open("rb") as f:
        image = ELFFile(f)
        entry = image.header.e_entry
        marker = image.get_section_by_name(".symtab").get_symbol_by_name("mark")[0].entry.st_value & ~1
        for seg in image.iter_segments(type="PT_LOAD"):
            start = seg.header.p_vaddr
            if not (FLASH <= start <= start + seg.header.p_memsz <= FLASH + CAP):
                raise ValueError("unexpected load address")
            uc.mem_write(start, seg.data())
    ticks = 0
    checkpoints = []

    def step(cpu, address, _size, _data):
        nonlocal ticks
        if address == marker:
            tag = cpu.reg_read(UC_ARM_REG_R0)
            if tag != len(checkpoints) + 1:
                raise RuntimeError(f"unexpected marker {tag} (zero indicates a panic)")
            checkpoints.append(ticks)
            print(f"marker {tag} at {ticks:,} instruction hooks", flush=True)
            if tag == 16:
                cpu.emu_stop()
        ticks += 1

    uc.hook_add(UC_HOOK_CODE, step)
    uc.emu_start(entry, 0, count=1_500_000_000)
    if len(checkpoints) != 16:
        raise RuntimeError("incomplete Cortex-M4 run")
    first = next(i for i, b in enumerate(uc.mem_read(RAM, CAP)) if b != 0xa5)
    print(f"Stack watermark {CAP-first:,} bytes in {CAP:,} bytes of RAM")
    print(f"One valid signature {checkpoints[1]-checkpoints[0]:,} instruction hooks")
    print(f"One public HD child {checkpoints[3]-checkpoints[2]:,} instruction hooks")
    print(f"One signature with self-check {checkpoints[5]-checkpoints[4]:,} instruction hooks")
    print(f"One hardened private child {checkpoints[7]-checkpoints[6]:,} instruction hooks")
    print(f"One normal private child {checkpoints[8]-checkpoints[7]:,} instruction hooks")
    print(f"One adaptor pre-signature {checkpoints[11]-checkpoints[10]:,} instruction hooks")
    print(f"One checked completion {checkpoints[12]-checkpoints[11]:,} instruction hooks")
    print(f"One two-party MuSig2 round {checkpoints[14]-checkpoints[13]:,} instruction hooks")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        measure(build(Path(sys.argv[1]), Path(tmp).resolve()))
