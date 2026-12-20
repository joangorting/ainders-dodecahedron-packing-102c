#!/usr/bin/env python3
"""
Master Verification Orchestrator for Tao Constant 102c v2.0.0
(Regular Dodecahedra, I_h, delta <= 0.936902555 at eps = 0).

Runs all static, exact-Q, symbolic algebraic (105->60), 2-chart collar coverage,
45-digit Gauss-Hermite quadrature, zero-FMA disassembly, negative-control/mutation,
and optional certification proof-log checks in a single command.
"""
import argparse
import os
import shutil
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run without -O / -OO")


def detect_default_cxx():
    env_cxx = os.environ.get("CXX")
    if env_cxx:
        return env_cxx
    for cand in ("clang++", "g++", "c++"):
        if shutil.which(cand):
            return cand
    return "c++"


def run_step(label, cmd, env=None):
    print(f"\n>>> [{label}] {' '.join(cmd)}", flush=True)
    r = subprocess.run(cmd, env=env)
    if r.returncode != 0:
        raise SystemExit(f"VERIFY_ALL FAIL at [{label}] (exit={r.returncode})")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sym-python", default=sys.executable, help="Python interpreter with sympy/mpmath for symbolic + quadrature checks")
    ap.add_argument("--cxx", default=detect_default_cxx(), help="C++17 compiler for compiled mutation negative controls")
    ap.add_argument("--logdir", default=None, help="Optional certification log directory to audit (Gate 5)")
    ap.add_argument("--skip-symbolic", action="store_true")
    ap.add_argument("--skip-quadrature", action="store_true")
    ap.add_argument("--skip-neg", action="store_true")
    ap.add_argument("--skip-binaries", action="store_true", help="Explicitly skip compiled-binary FMA & negative-control checks (marks run PARTIAL)")
    args = ap.parse_args()
    if args.logdir == "NONE":
        ap.error("NONE is reserved. Use --logdir logs for Gate 5 or omit --logdir for a partial run.")

    base = os.path.dirname(os.path.abspath(__file__))
    py = sys.executable
    env = dict(os.environ)
    env["CXX"] = args.cxx
    skipped = []
    if not args.logdir:
        skipped.append("production log audit")
    if not args.skip_symbolic and not os.path.isfile(os.path.join(base, "prove_syzygy_60_m12_exact.py")):
        raise SystemExit("Required symbolic syzygy proof script is absent")
    if not os.path.isfile(os.path.join(base, "certify_102c_collar_fast.cpp")):
        raise SystemExit("Required Gate 4c collar source is absent")

    ver_cmd = [
        py, "-I", os.path.join(base, "verify_102c_sub937_full.py"),
        os.path.join(base, "cert_102c_m12_60grp_sealed_v4.json"),
        os.path.join(base, "syzygy_60_m12_exact.json"),
        os.path.join(base, "cert_102c_m12_60grp_sealed_v4_d0.h"),
        os.path.join(base, "cert_102c_m12_60grp_sealed_v4_bulk02.h"),
        args.logdir if args.logdir else "NONE",
    ]
    if not args.skip_symbolic:
        ver_cmd.extend(["--sym-python", args.sym_python])
    else:
        skipped.append("symbolic-syzygy")
    run_step("1. Exact-Q Verifier (Gates 1-4c + Symbolic Gate 3 + Optional Gate 5)", ver_cmd)

    run_step("2. Self-Contained Stdlib 2-Chart Collar Coverage Companion Audit", [
        py, "-I", os.path.join(base, "verify_102c_2chart_collar_exact.py"), "5000",
    ])

    if not args.skip_quadrature:
        run_step("3. Independent 45-Digit 15^3 Gauss-Hermite Quadrature Cross-Check", [
            args.sym_python, "-I", os.path.join(base, "verify_quadrature_crosscheck.py"),
            os.path.join(base, "cert_102c_m12_60grp_sealed_v4.json"),
            os.path.join(base, "syzygy_60_m12_exact.json"),
        ])
    else:
        skipped.append("quadrature")

    run_step("4a. Disassembly Zero-FMA Audit Self-Test", [
        py, "-I", "-S", "-B", os.path.join(base, "audit_fma.py"), "--test",
    ])
    col_bin = os.path.join(base, "certify_102c_v2_collar")
    blk_bin = os.path.join(base, "certify_102c_v2_bulk")
    have_bins = os.path.isfile(col_bin) and os.path.isfile(blk_bin)
    if args.skip_binaries:
        skipped.append("binary-fma-and-neg-controls")
    else:
        if not have_bins:
            raise SystemExit(
                f"VERIFY_ALL FAIL: compiled binaries missing ({col_bin}, {blk_bin}). "
                "Run `make all` first, or pass --skip-binaries explicitly for a PARTIAL static-only run."
            )
        run_step("4b. FMA Audit Collar Binary", [py, "-I", "-S", "-B", os.path.join(base, "audit_fma.py"), col_bin])
        run_step("4c. FMA Audit Bulk Binary", [py, "-I", "-S", "-B", os.path.join(base, "audit_fma.py"), blk_bin])
        if not args.skip_neg:
            run_step("5. Adversarial Negative Controls & C++ Mutation Suite (48 tests)", [
                py, "-I", os.path.join(base, "test_negative_controls.py"),
            ], env=env)
        else:
            skipped.append("neg-controls")

    print("\n" + "=" * 80)
    if skipped:
        print(f"VERIFY_ALL (Tao 102c v2.0.0): PARTIAL PASS (skipped: {', '.join(skipped)})!")
    else:
        print("VERIFY_ALL (Tao 102c v2.0.0): PASS (full suite with archived log audit)")
    print("=" * 80)


if __name__ == "__main__":
    main()
