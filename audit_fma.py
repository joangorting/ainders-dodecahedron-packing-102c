#!/usr/bin/env python3
"""
Hardened Binary Disassembly FMA Auditor for Tao Constant 102c v2 RC1.
Usage:
  python3 -I -S -B audit_fma.py <binary_path> [objdump_cmd]
  python3 -I -S -B audit_fma.py --test

Checks disassembly of the actual compiled executable for ANY fused multiply-add/sub:
  - x86 / x86_64 FMA3 & FMA4: v?f(n)?m(add|sub|addsub|subadd).*
  - AArch64 scalar / NEON / SVE: fmadd, fmsub, fnmadd, fnmsub, fmla*, fmls*, fmad, fmsb, fnmad, fnmsb
  - POWER VSX: x[sv](n)?m(add|sub).*
  - s390x: maeb*, madb*, mseb*, msdb*, wfn?m[as]db
  - RISC-V: f(n)?m(add|sub).*
Eliminates false positives on AArch64 fmax/fmaxnm/fmaxp/fmaxv/fmin* instructions,
does NOT count non-IEEE fmulx as a plain IEEE FP multiply, and parses both
`objdump -d --no-show-raw-insn`, `objdump -d` (with raw hex bytes), and `otool -tV`.
Note: This is a disassembly mnemonic check, complemented by the runtime IEEE-754
FE_UPWARD startup self-test inside each C++ binary.
"""
import hashlib
import re
import subprocess
import sys
from pathlib import Path

if not __debug__:
    sys.exit("Run without -O / -OO")

FMA_RE = re.compile(
    r"^(?:"
    r"v?fn?m(?:add|sub|addsub|subadd)[0-9a-z.]*"   # x86 FMA3/FMA4, AArch64 fmadd/fmsub/fnmadd/fnmsub, RISC-V
    r"|fn?m(?:ad|sb)(?:\.[a-z0-9]+)?"              # AArch64 SVE fmad/fmsb/fnmad/fnmsb
    r"|v?fn?ml[as][a-z0-9.]*"                      # AArch64 NEON/SVE fmla/fmls/fmlal/fmlsl
    r"|x[sv]n?m(?:add|sub)[a-z0-9.]*"              # POWER VSX
    r"|(?:m[as][ed]b[r]?|wfn?m[as]db)"             # s390x
    r")$"
)

# Plain IEEE-754 floating-point multiply (excludes AArch64 non-IEEE fmulx)
MUL_RE = re.compile(
    r"^(?:"
    r"v?mul[ps][dsh]"                              # x86 scalar/packed FP mul
    r"|fmul(?:\.[0-9]*[dsh])?"                     # AArch64 scalar/NEON/SVE IEEE FP mul (not fmulx)
    r"|fmul\.[dsq]"                                # RISC-V
    r"|x[sv]mul[sd]p"                              # POWER VSX
    r")$"
)

# Matches objdump (--no-show-raw-insn or with raw hex bytes) and otool -tV lines
LINE_RE = re.compile(
    r"^\s*(?:0x)?[0-9a-f]+(?:[:\s]\s*(?:(?:[0-9a-f]{2}|[0-9a-f]{8})\s+)*)([a-z][a-z0-9_.]*)\b",
    re.M,
)


def extract_mnemonics(text):
    ops = []
    for line in text.lower().splitlines():
        s = line.strip()
        if not s:
            continue
        # objdump format: "  100003a40:  [optional hex bytes]  mnemonic  operands"
        m = re.match(r"^(?:0x)?[0-9a-f]+:\s+(?:(?:[0-9a-f]{2}|[0-9a-f]{4}|[0-9a-f]{8})\s+)*([a-z][a-z0-9_.]*)\b", s)
        if m:
            ops.append(m.group(1))
            continue
        # otool -tV format: "0000000100003a40\tmnemonic\toperands"
        m2 = re.match(r"^[0-9a-f]{8,16}\t([a-z][a-z0-9_.]*)\b", s)
        if m2:
            ops.append(m2.group(1))
    return ops


def inspect(text):
    ops = extract_mnemonics(text)
    fused = [op for op in ops if FMA_RE.match(op)]
    mul = [op for op in ops if MUL_RE.match(op)]
    print("instructions", len(ops), "FP mul", len(mul), "FMA candidates", len(fused), sorted(set(fused)))
    if not ops or not mul or fused:
        raise ValueError(
            f"FMA audit failed: ops={len(ops)}, mul={len(mul)}, fused={sorted(set(fused))}"
        )


def run_self_tests():
    # Positive controls: objdump without raw bytes, objdump with raw bytes, otool -tV, and fmax/fmaxnm
    for snippet in [
        "  1b: mulss xmm0, xmm1",
        "  1b: vmulpd ymm0, ymm1, ymm2",
        "  1b: fmul d0, d1, d2",
        "  100003a40: 1e610800 \tfmul d0, d1, d2",
        "0000000100003a40\tfmul\td0, d1, d2",
        "  1b: fmul.2d v0, v1, v2",
        "  1b: fmul d0, d1, d2\n  1f: fmax d0, d1, d2\n  23: fmaxnm d0, d1, d2\n  27: fmaxv s0, v1.4s",
    ]:
        inspect(snippet)

    # Negative controls: every FMA family + empty + non-IEEE fmulx-only MUST raise ValueError
    bad_ops = (
        "vfmadd132pd", "vfmadd213sd", "vfmsub231pd", "vfnmadd132sd", "vfnmsub231ss",
        "vfmaddsub213pd", "vfmsubadd132pd", "fmaddpd", "fmsubsd",
        "fmadd", "fmsub", "fnmadd", "fnmsub",
        "fmla", "fmla.2d", "fmls", "fmls.2d", "fmlal",
        "fmad", "fmsb", "fnmad", "fnmsb",
        "xvmaddadp", "xvnmaddmdp", "xsmaddadp", "xsnmsubmdp",
        "madbr", "msdb", "wfmadb", "wfnmsdb",
        "fmadd.d", "fnmsub.d",
    )
    bad_snippets = [
        "",
        "  3: add rax, rbx",
        "  1b: fmulx d0, d1, d2",
    ] + [f"  b: fmul d0, d1, d2\n  2: {op} x" for op in bad_ops]
    for bad in bad_snippets:
        try:
            inspect(bad)
        except ValueError:
            continue
        raise RuntimeError(f"Negative control was erroneously accepted: {bad!r}")
    print(f"Controls OK ({len(bad_ops)} FMA ops + fmulx-only rejected; objdump/otool/fmax/fmaxnm accepted)")


def main():
    if sys.argv[1:] == ["--test"]:
        run_self_tests()
        return
    if len(sys.argv) < 2:
        sys.exit("Usage: audit_fma.py <binary> [objdump]  OR  audit_fma.py --test")
    p = Path(sys.argv[1]).resolve(strict=True)
    print("sha256", hashlib.sha256(p.read_bytes()).hexdigest())
    objdump = sys.argv[2] if len(sys.argv) > 2 else "objdump"
    out = subprocess.run(
        [objdump, "-d", "--no-show-raw-insn", str(p)],
        text=True,
        stdout=subprocess.PIPE,
        check=True,
    )
    inspect(out.stdout)


if __name__ == "__main__":
    main()
