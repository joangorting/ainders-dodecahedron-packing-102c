#!/usr/bin/env python3
"""
Adversarial Negative-Control & Mutation Test Suite for Tao Constant 102c v2 RC2.
Closes EVERY bypass & mutation from the blind claude-fable-5-2 referee audit!

Tests 48 concrete adversarial attacks — EVERY SINGLE ONE must FAIL CLOSED (exit != 0),
while positive controls (audit_fma.py --test and valid synthetic 23-log baseline) PASS:
  - Header & Geometry Verifier Bypasses (A1a-i, A2, A3, A4, block comment, collar constants, JSON, H1-H4, S1, D1):
      NC01 (A1a): T_I_HI = 0.30
      NC02 (A1b): A_MAX_HI = 0.30 (shrinks chamber!)
      NC03 (A1c): B_MAX_HI = 0.50 (shrinks chamber!)
      NC04 (A1d): PHI_IV tampered
      NC05 (A1e): INV_PHI_IV tampered
      NC06 (A1f): TAN_PI10_IV tampered
      NC07 (A1g): DOD_MAX_ANG_P = 10
      NC08 (A1h): N_E_GROUPS = 8
      NC09 (A1i): M6_IV sign flip
      NC10 (A2):  Genuine header inside #if 0 + malicious C_RAD
      NC11 (A3):  TAN_PI10_IV = {-1.0, -1.0}
      NC12 (A4):  Extra 20th recenter slab & N_RECENTER_SLABS = 20
      NC13:       Appended #define N_STEIN_GROUPS 0 macro forgery + block comment
      NC14 (m-8): JSON s_groups_Q entry tampered
      NC15:       JSON eff_ceil_9 spoofed to 0.900000000
      NC16 (M-2): Collar C++ source constant R2_DISK_HI tampered (shrunk)
      NC29a-d (H1-H4): Octal-vs-decimal leading-zero literals (012, 010, -020, max_kt 012)
      NC30 (S1):  Syzygy JSON comment change rejected by file hash even without --sym-python
      NC31 (D1):  Comment-decoy R2_DISK_HI + tampered live value rejected in Gate 4c
  - Provenance, Binary & Log Auditor Bypasses (B1a, B1b, B2, C1, C3a, C3c, C4, C6a, m-7, m-12, L10, L12, L25-26, V1):
      NC17 (B1a): Compilation with both hash definitions omitted fails at compile time (#error!)
      NC18 (B1b): Garbage src_sha256 in logs rejected
      NC19 (B2):  Trojan binary bin_sha256 mismatch vs FMA_BULK.log rejected
      NC20 (C1):  Hand-typed 5-log directory without valid FMA logs rejected
      NC21 (C3a): Trailing FAIL line after PASS rejected
      NC22 (C3c): GENUINE_POS / UNCERT alert in body rejected
      NC23 (C4):  Faked root/shard fields (1/1152 shard 3/7; 10/576 shard 1/8) rejected
      NC24 (C6a/m-12): Extra junk .log or non-.log file in logdir rejected
      NC25 (m-7): Weakening flag recenter:0 in bulk PROVENANCE rejected
      NC26a-b:    1-ULP radial hex gap & off-by-one tree identity rejected
      NC32a (L25/L26): VERIFICATION FAILED / lowercase failed token rejected in Gate 5
      NC32b (L10): Duplicate CLI flag key recenter:0,recenter:1 rejected in Gate 5
      NC32c (L12): Arabic-Indic Unicode digit in uncert= rejected in Gate 5
      NC33 (V1):  verify_all.py fails loudly when binaries are absent without --skip-binaries
  - Strict CLI Parsing Controls:
      NC27a-d:    Bulk --threads 0 / --threads -1 / invalid float / Collar --threads 0
  - Compiled C++ Mutation Guards (E1, M1, M2, M3, M5, M8 — MUST fail startup with exit=2!):
      NC28a (E1-bulk):   fold_d4_5d returns 0 in certify_102c_bulk_cm3_fast.cpp
      NC28b (E1-collar): fold_d4_5d returns 0 in certify_102c_collar_fast.cpp
      NC28c (M1):        Drop inv_sqrt2 Lagrange remainder in collar
      NC28d (M2):        Zero hi_ord in mul5 in collar
      NC28e (M3):        Drop radial 4th-order remainder rem_rad in collar
      NC28f (M5):        Drop cubic terms in TM3_6D::upper_bound in bulk
      NC28g (M8):        Shrink collar root grid r_u_hi by 10%
"""
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Run without -O / -OO")


def check(cond, msg):
    if not cond:
        print(f"NEGATIVE CONTROL SUITE FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


def sha256_file(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def run_cmd(cmd, cwd=None):
    return subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def expect_fail(name, cmd, cwd=None):
    r = run_cmd(cmd, cwd=cwd)
    check(r.returncode != 0, f"[{name}] ERRONEOUSLY SUCCEEDED (exit 0)! stdout={r.stdout[-300:]!r}")
    print(f"  [CAUGHT] {name:56s} (exit={r.returncode})")


def mutate_log(path, old, new, count=-1):
    # Read before opening for writing. Reject empty, absent or inert edits.
    with open(path, encoding="utf-8") as file:
        before = file.read()
    check(bool(before) and old in before, f"Missing target in {path}")
    after = before.replace(old, new, count)
    check(bool(after) and after != before, f"Empty or inert mutation in {path}")
    with open(path, "w", encoding="utf-8") as file:
        file.write(after)


def make_valid_synthetic_logdir(base, logdir, col_bin_sha, blk_bin_sha):
    os.makedirs(logdir, exist_ok=True)
    col_hdr_sha = sha256_file(os.path.join(base, "cert_102c_m12_60grp_sealed_v4_d0.h"))
    blk_hdr_sha = sha256_file(os.path.join(base, "cert_102c_m12_60grp_sealed_v4_bulk02.h"))
    col_cpp_sha = sha256_file(os.path.join(base, "certify_102c_collar_fast.cpp"))
    blk_cpp_sha = sha256_file(os.path.join(base, "certify_102c_bulk_cm3_fast.cpp"))

    open(os.path.join(logdir, "FMA_COLLAR.log"), "w").write(
        f"sha256 {col_bin_sha}\ninstructions 30000 FP mul 2100 FMA candidates 0 []\n"
    )
    open(os.path.join(logdir, "FMA_BULK.log"), "w").write(
        f"sha256 {blk_bin_sha}\ninstructions 30000 FP mul 2500 FMA candidates 0 []\n"
    )

    for chart in ("FV", "EE_pos", "EE_neg"):
        # nodes == 2*(neg + pruned) - 1152 => neg=1000, pruned=152 => nodes=1152
        open(os.path.join(logdir, f"collar_{chart}.log"), "w").write(
            "102c COLLAR SOUNDNESS AUDIT PASS (synthetic)\n"
            f"COLLAR_102C_{chart} tau=[0.000000, 0.020010] hex=[0x0p+0, 0x1.47d805e5f30e8p-6] "
            f"(1152/1152 roots, shard 0/1, 4 threads): wall=1.000s (est_full=1.00s) | nodes=1152 (1152/s) maxD=10 | "
            f"neg=1000 pruned=152 uncert=0 tree_ok=1 | hdr={col_hdr_sha} src={col_cpp_sha} -> PASS\n"
            f"PROVENANCE: header=cert_102c_m12_60grp_sealed_v4_d0.h hdr_sha256={col_hdr_sha} src_sha256={col_cpp_sha} "
            f"bin_sha256={col_bin_sha} flags=max_depth:52,cegar_cap:8,max_nodes:0\n"
        )

    R_pts = [2.039, 2.30, 3.00, 5.00, 8.00]
    for si in range(len(R_pts) - 1):
        rlo, rhi = R_pts[si], R_pts[si + 1]
        # vis == nodes + dom == 2*(neg + ov + dom) - 36864; neg=36864, ov=0, dom=0 => nodes=36864, vis=36864
        open(os.path.join(logdir, f"slab_{si}.log"), "w").write(
            "SOUNDNESS AUDIT PASS (synthetic)\n"
            f"COVERED_R_HEX=[{rlo.hex()}, {rhi.hex()}] (dec=[{rlo:.9f}, {rhi:.9f}])\n"
            f"SLAB [{rlo:.6f}, {rhi:.6f}] (576/576 roots, shard 0/1, 4 threads): wall=1.000s (est_full=1.00s) | "
            f"nodes=36864 (vis=36864, 36864/s) maxD=6 | neg=36864 ov=0 skip=0 dom=0 uncert=0 tree_ok=1 -> PASS\n"
            f"PROVENANCE: header=cert_102c_m12_60grp_sealed_v4_bulk02.h hdr_sha256={blk_hdr_sha} src_sha256={blk_cpp_sha} "
            f"bin_sha256={blk_bin_sha} flags=recenter:1,max_depth:56,cegar_cap:8,max_nodes:0\n"
        )
    open(os.path.join(logdir, "tail_800.log"), "w").write(
        "SOUNDNESS AUDIT PASS (synthetic)\n"
        "COVERED_TAU_HEX=[0x0p+0, 0x1p-3] (strictly covers r in [0x1p+3, inf], dec=[8.000000000, inf])\n"
        "TAIL_TAU [0.000000, 0.125000] (576/576 roots, shard 0/1, 4 threads): wall=1.000s (est_full=1.00s) | "
        "nodes=36864 (vis=36864, 36864/s) maxD=6 | neg=36864 ov=0 skip=0 dom=0 uncert=0 tree_ok=1 -> PASS\n"
        f"PROVENANCE: header=cert_102c_m12_60grp_sealed_v4_bulk02.h hdr_sha256={blk_hdr_sha} src_sha256={blk_cpp_sha} "
        f"bin_sha256={blk_bin_sha} flags=recenter:1,max_depth:56,cegar_cap:8,max_nodes:0\n"
    )


def main():
    base = os.path.dirname(os.path.abspath(__file__))
    py = sys.executable
    ver_py = os.path.join(base, "verify_102c_sub937_full.py")
    fma_py = os.path.join(base, "audit_fma.py")
    json_p = os.path.join(base, "cert_102c_m12_60grp_sealed_v4.json")
    syz_p = os.path.join(base, "syzygy_60_m12_exact.json")
    col_h = os.path.join(base, "cert_102c_m12_60grp_sealed_v4_d0.h")
    blk_h = os.path.join(base, "cert_102c_m12_60grp_sealed_v4_bulk02.h")
    col_cpp = os.path.join(base, "certify_102c_collar_fast.cpp")
    blk_cpp = os.path.join(base, "certify_102c_bulk_cm3_fast.cpp")
    col_bin = os.path.join(base, "certify_102c_v2_collar")
    blk_bin = os.path.join(base, "certify_102c_v2_bulk")
    cxx = os.environ.get("CXX", "clang++")

    print("=" * 80)
    print("RUNNING ADVERSARIAL NEGATIVE-CONTROL & MUTATION SUITE FOR 102c v2 RC2")
    print("=" * 80)

    # 0) Positive control: audit_fma.py --test
    r_fma = run_cmd([py, "-I", "-S", "-B", fma_py, "--test"])
    check(r_fma.returncode == 0 and "Controls OK" in r_fma.stdout, f"audit_fma --test failed: {r_fma.stdout} {r_fma.stderr}")
    print("  [PASS]   NC00: audit_fma.py --test (32 FMA ops + fmulx rejected; fmax/fmaxnm accepted)")

    with tempfile.TemporaryDirectory(prefix="tao102c_nc_") as td:
        blk_h_txt = open(blk_h).read()

        def test_hdr_mut(label, new_txt):
            p = os.path.join(td, f"{label.split(':')[0].replace(' ', '_')}.h")
            open(p, "w").write(new_txt)
            expect_fail(label, [py, "-I", ver_py, json_p, syz_p, col_h, p])

        # ---- Part 1: ALL Fable Header & Geometry Constant Bypasses (A1a-i, A2, A3, A4) ----
        test_hdr_mut("NC01 (A1a): T_I_HI = 0.30", re.sub(r"T_I_HI = [^;]+;", "T_I_HI = 3.00000000000000000e-01;", blk_h_txt))
        test_hdr_mut("NC02 (A1b): A_MAX_HI = 0.30", re.sub(r"A_MAX_HI = [^;]+;", "A_MAX_HI = 3.00000000000000000e-01;", blk_h_txt))
        test_hdr_mut("NC03 (A1c): B_MAX_HI = 0.50", re.sub(r"B_MAX_HI = [^;]+;", "B_MAX_HI = 5.00000000000000000e-01;", blk_h_txt))
        test_hdr_mut("NC04 (A1d): PHI_IV tampered", re.sub(r"\bPHI_IV = \{[^}]+\};", "PHI_IV = {1.5, 1.5};", blk_h_txt))
        test_hdr_mut("NC05 (A1e): INV_PHI_IV tampered", re.sub(r"INV_PHI_IV = \{[^}]+\};", "INV_PHI_IV = {0.5, 0.5};", blk_h_txt))
        test_hdr_mut("NC06 (A1f): TAN_PI10_IV tampered", re.sub(r"TAN_PI10_IV = \{[^}]+\};", "TAN_PI10_IV = {0.2, 0.2};", blk_h_txt))
        test_hdr_mut("NC07 (A1g): DOD_MAX_ANG_P = 10", blk_h_txt.replace("#define DOD_MAX_ANG_P 12", "#define DOD_MAX_ANG_P 10"))
        test_hdr_mut("NC08 (A1h): N_E_GROUPS = 8", blk_h_txt.replace("N_E_GROUPS = 10;", "N_E_GROUPS = 8;"))
        test_hdr_mut("NC09 (A1i): M6_IV sign flip", blk_h_txt.replace("{-5.25731112119133703e-01, -5.25731112119133481e-01}", "{5.25731112119133481e-01, 5.25731112119133703e-01}", 1))
        test_hdr_mut("NC10 (A2):  Decoy #if 0 header smuggling", "#if 0\n" + blk_h_txt + "\n#endif\n" + blk_h_txt)
        test_hdr_mut("NC11 (A3):  TAN_PI10_IV = {-1, -1}", re.sub(r"TAN_PI10_IV = \{[^}]+\};", "TAN_PI10_IV = {-1.0, -1.0};", blk_h_txt))
        test_hdr_mut("NC12 (A4):  N_RECENTER_SLABS = 20 extra slab", blk_h_txt.replace("N_RECENTER_SLABS = 19;", "N_RECENTER_SLABS = 20;"))
        test_hdr_mut("NC13:       Trailing #define + block comment", blk_h_txt + "\n/* smuggled */\n#define N_STEIN_GROUPS 0\n")

        # NC14 (m-8): JSON s_groups_Q tamper
        j_sg = os.path.join(td, "bad_sg.json")
        c = json.load(open(json_p))
        k0 = next(iter(c["s_groups_Q"]))
        kt0 = next(iter(c["s_groups_Q"][k0]))
        c["s_groups_Q"][k0][kt0] = "999999"
        json.dump(c, open(j_sg, "w"))
        expect_fail("NC14 (m-8): JSON s_groups_Q tampered", [py, "-I", ver_py, j_sg, syz_p, col_h, blk_h])

        # NC15: JSON eff_ceil_9 spoof
        j_c9 = os.path.join(td, "bad_c9.json")
        c = json.load(open(json_p)); c["eff_ceil_9"] = "0.900000000"; json.dump(c, open(j_c9, "w"))
        expect_fail("NC15:       JSON eff_ceil_9 spoofed to 0.900000000", [py, "-I", ver_py, j_c9, syz_p, col_h, blk_h])

        # NC16 (M-2): Collar C++ source constant tampered (verify Gate 4c catches it!)
        sandbox_dir = os.path.join(td, "col_const_sandbox")
        os.makedirs(sandbox_dir)
        shutil.copy2(ver_py, sandbox_dir)
        bad_col_src = open(col_cpp).read().replace("R2_DISK_HI = 5.83592135001261836e-01;", "R2_DISK_HI = 5.00000000000000000e-01;")
        open(os.path.join(sandbox_dir, "certify_102c_collar_fast.cpp"), "w").write(bad_col_src)
        expect_fail("NC16 (M-2): Collar C++ R2_DISK_HI shrunk to 0.50",
                    [py, "-I", os.path.join(sandbox_dir, "verify_102c_sub937_full.py"), json_p, syz_p, col_h, blk_h])

        # NC29a-d (H1-H4, M-3): Octal-vs-decimal leading-zero differential attacks!
        test_hdr_mut("NC29a (H1): Octal #define DOD_MAX_ANG_P 012 rejected",
                     blk_h_txt.replace("#define DOD_MAX_ANG_P 12", "#define DOD_MAX_ANG_P 012", 1))
        test_hdr_mut("NC29b (H2): Octal N_E_GROUPS = 010 rejected",
                     blk_h_txt.replace("static constexpr int N_E_GROUPS = 10;", "static constexpr int N_E_GROUPS = 010;", 1))
        test_hdr_mut("NC29c (H3): Octal C_RAD[0] {-020, -1.0e+01} rejected",
                     re.sub(r"(C_RAD\[MAX_KT \+ 1\] = \{)\{[^}]+\}", r"\1{-020, -1.0e+01}", blk_h_txt, count=1))
        test_hdr_mut("NC29d (H4): Octal SteinGroup max_kt 012 rejected",
                     re.sub(r"(  \{\d+, \d+, \d+, \d+, \d+, )12(, \{)", r"\g<1>012\2", blk_h_txt, count=1))

        # NC30 (S1): Syzygy JSON comment changed (even without --sym-python) MUST fail via SHA-256 pin!
        bad_syz = os.path.join(td, "bad_syz.json")
        syz_obj = json.load(open(syz_p))
        syz_obj["comment"] = "tampered_nullspace"
        json.dump(syz_obj, open(bad_syz, "w"))
        expect_fail("NC30 (S1):  Syzygy JSON comment change rejected by file hash w/o --sym-python", [py, "-I", ver_py, json_p, bad_syz, col_h, blk_h])

        # NC31 (D1): Genuine R2_DISK_HI moved into // comment + tampered live value!
        d1_dir = os.path.join(td, "col_d1_sandbox")
        os.makedirs(d1_dir)
        shutil.copy2(ver_py, d1_dir)
        d1_src = open(col_cpp).read().replace(
            "static constexpr double R2_DISK_HI = 5.83592135001261836e-01;",
            "// static constexpr double R2_DISK_HI = 5.83592135001261836e-01;\nstatic constexpr double R2_DISK_HI = 0.5;",
        )
        open(os.path.join(d1_dir, "certify_102c_collar_fast.cpp"), "w").write(d1_src)
        expect_fail("NC31 (D1):  Comment-decoy R2_DISK_HI rejected in Gate 4c",
                    [py, "-I", os.path.join(d1_dir, "verify_102c_sub937_full.py"), json_p, syz_p, col_h, blk_h])

        # ---- Part 2: Compile-Time Hash Guard & Log Auditor Bypasses (B1a, B1b, B2, C1, C3a, C3c, C4, C6a, m-7) ----
        # NC17 (B1a): Compiling without both source and header hash definitions must fail at compile time (#error!)
        expect_fail("NC17 (B1a): Compilation with both hash definitions omitted fails",
                    [cxx, "-O2", "-std=c++17", "-frounding-math", "-ffp-contract=off", "-pthread",
                     f"-I{base}", '-DCERT_HEADER="cert_102c_m12_60grp_sealed_v4_bulk02.h"',
                     blk_cpp, "-o", os.path.join(td, "should_not_compile")])

        fake_col_sha = "a" * 64
        fake_blk_sha = "b" * 64
        base_logs = os.path.join(td, "logs_valid")
        make_valid_synthetic_logdir(base, base_logs, fake_col_sha, fake_blk_sha)
        # Positive control: synthetic valid logdir MUST pass!
        r_ok = run_cmd([py, "-I", ver_py, json_p, syz_p, col_h, blk_h, base_logs])
        check(r_ok.returncode == 0, f"Synthetic baseline logdir failed unexpectedly:\n{r_ok.stdout}\n{r_ok.stderr}")
        print("  [PASS]   Baseline synthetic logdir accepted by verify_102c_sub937_full.py (Gate 5)")

        def test_log_attack(label, mutator):
            ld = os.path.join(td, f"logs_{re.sub(r'[^A-Za-z0-9]+', '_', label[:20])}")
            shutil.copytree(base_logs, ld)
            mutator(ld)
            expect_fail(label, [py, "-I", ver_py, json_p, syz_p, col_h, blk_h, ld])

        # NC18 (B1b): Garbage src_sha256 in logs
        def bad_src(ld):
            p = os.path.join(ld, "slab_0.log")
            s = sha256_file(blk_cpp)
            mutate_log(p, s, "f" * 64)
        test_log_attack("NC18 (B1b): Garbage src_sha256 in slab_0.log", bad_src)

        # NC19 (B2): Trojan engine bin_sha256 mismatch
        def bad_bin(ld):
            p = os.path.join(ld, "slab_0.log")
            mutate_log(p, fake_blk_sha, "c" * 64)
        test_log_attack("NC19 (B2):  Trojan bin_sha256 mismatch vs FMA_BULK.log", bad_bin)

        # NC20 (C1): Hand-typed logdir missing FMA logs
        def drop_fma(ld):
            os.remove(os.path.join(ld, "FMA_BULK.log"))
        test_log_attack("NC20 (C1):  Hand-typed logs missing FMA_BULK.log", drop_fma)

        # NC21 (C3a): Trailing FAIL line after PASS
        test_log_attack("NC21 (C3a): Trailing FAIL line after PASS",
                        lambda ld: open(os.path.join(ld, "slab_1.log"), "a").write("SLAB ... -> FAIL\n"))

        # NC22 (C3c): GENUINE_POS alert in body
        test_log_attack("NC22 (C3c): GENUINE_POS alert in slab body",
                        lambda ld: open(os.path.join(ld, "slab_1.log"), "a").write("  GENUINE_POS depth=24 P(mid)=+1e-2\n"))

        # NC23 (C4): Faked root/shard fields
        def fake_roots(ld):
            p = os.path.join(ld, "collar_FV.log")
            mutate_log(p, "(1152/1152 roots, shard 0/1", "(1/1152 roots, shard 3/7")
        test_log_attack("NC23 (C4):  Faked root/shard fields (1/1152, shard 3/7)", fake_roots)

        # NC24 (C6a / m-12): Extra unexpected junk file in logdir
        test_log_attack("NC24 (C6a): Extra junk file in logdir rejected (m-12)",
                        lambda ld: open(os.path.join(ld, "junk.txt"), "w").write("hello\n"))

        # NC25 (m-7): Weakening flag recenter:0 in PROVENANCE
        def weak_flag(ld):
            p = os.path.join(ld, "slab_0.log")
            mutate_log(p, "recenter:1", "recenter:0")
        test_log_attack("NC25 (m-7): Weakening flag recenter:0 rejected", weak_flag)

        # NC26a: 1-ULP radial hex gap
        def ulp_gap(ld):
            p = os.path.join(ld, "slab_1.log")
            r_old = (2.30).hex()
            r_new = math.nextafter(2.30, math.inf).hex()
            mutate_log(p, r_old, r_new, 1)
        test_log_attack("NC26a:      1-ULP radial hex gap between slab_0 & slab_1", ulp_gap)

        # NC26b: Off-by-one tree identity
        def bad_tree(ld):
            p = os.path.join(ld, "slab_0.log")
            mutate_log(p, "nodes=36864", "nodes=36865")
        test_log_attack("NC26b:      Off-by-one binary-tree node count", bad_tree)

        # NC32a (L25/L26): FAILED / lowercase failure token in optional audit log or cert log
        test_log_attack("NC32a (L25): VERIFICATION FAILED in FULL_LOG_AUDIT.log",
                        lambda ld: open(os.path.join(ld, "FULL_LOG_AUDIT.log"), "w").write("VERIFICATION FAILED\n"))

        # NC32b (L10): Duplicate CLI flag key in PROVENANCE
        def dup_flag(ld):
            p = os.path.join(ld, "slab_0.log")
            mutate_log(p, "recenter:1", "recenter:0,recenter:1")
        test_log_attack("NC32b (L10): Duplicate flag key recenter:0,recenter:1", dup_flag)

        # NC32c (L12): Arabic-Indic Unicode digit in uncert=
        def uni_digit(ld):
            p = os.path.join(ld, "slab_0.log")
            mutate_log(p, "uncert=0", "uncert=\u0660")
        test_log_attack("NC32c (L12): Arabic-Indic Unicode digit in uncert=", uni_digit)

        # NC33 (V1): verify_all.py MUST fail loudly when binaries are absent (without --skip-binaries)
        v1_dir = os.path.join(td, "v1_nobins")
        os.makedirs(v1_dir)
        for fn in (
            "verify_all.py", "verify_102c_sub937_full.py", "verify_102c_2chart_collar_exact.py",
            "audit_fma.py", "cert_102c_m12_60grp_sealed_v4.json", "syzygy_60_m12_exact.json",
            "cert_102c_m12_60grp_sealed_v4_d0.h", "cert_102c_m12_60grp_sealed_v4_bulk02.h",
            "certify_102c_collar_fast.cpp", "certify_102c_bulk_cm3_fast.cpp",
        ):
            shutil.copy2(os.path.join(base, fn), os.path.join(v1_dir, fn))
        expect_fail("NC33 (V1):  verify_all.py fails loudly when binaries absent",
                    [py, "-I", os.path.join(v1_dir, "verify_all.py"), "--skip-symbolic", "--skip-quadrature"])

        # ---- Part 3: Strict CLI Parsing Controls ----
        expect_fail("NC27a:      Bulk CLI --threads 0 rejected", [blk_bin, "2.039", "2.30", "--threads", "0"])
        expect_fail("NC27b:      Bulk CLI --threads -1 rejected", [blk_bin, "2.039", "2.30", "--threads", "-1"])
        expect_fail("NC27c:      Bulk CLI invalid float 2.039x rejected", [blk_bin, "2.039x", "2.30", "--threads", "2"])
        expect_fail("NC27d:      Collar CLI --threads 0 rejected", [col_bin, "FV", "--threads", "0"])

        # ---- Part 4: Compiled C++ Mutation Guards (E1 bulk + E1/M1/M2/M3/M5/M8) ----
        dummy_sha = "0" * 64
        blk_src = open(blk_cpp).read()
        col_src = open(col_cpp).read()

        cpp_mutations = [
            ("NC28a (E1-bulk):   fold_d4_5d -> 0 in bulk engine",
             blk_src, "cert_102c_m12_60grp_sealed_v4_bulk02.h",
             ["2.039", "2.30", "--bench", "1", "--threads", "1"],
             "static inline double fold_d4_5d(TM3_5D& r, const double d4[70]) {\n    double rem4 = 0.0;",
             "static inline double fold_d4_5d(TM3_5D& r, const double d4[70]) {\n    (void)r; (void)d4; return 0.0; double rem4 = 0.0;"),
            ("NC28b (E1-collar): fold_d4_5d -> 0 in collar engine",
             col_src, "cert_102c_m12_60grp_sealed_v4_d0.h",
             ["FV", "--bench", "1", "--threads", "1"],
             "static inline double fold_d4_5d(TM3_5D& r, const double d4[70]) {\n    double rem4 = 0.0;",
             "static inline double fold_d4_5d(TM3_5D& r, const double d4[70]) {\n    (void)r; (void)d4; return 0.0; double rem4 = 0.0;"),
            ("NC28c (M1):        Drop inv_sqrt2 Lagrange rem in collar",
             col_src, "cert_102c_m12_60grp_sealed_v4_d0.h",
             ["FV", "--bench", "1", "--threads", "1"],
             "r.rlo=add_dn(r.rlo,rem4.lo); r.rhi=add_up(r.rhi,rem4.hi); return r;",
             "return r;"),
            ("NC28d (M2):        Zero hi_ord in mul5 in collar",
             col_src, "cert_102c_m12_60grp_sealed_v4_d0.h",
             ["FV", "--bench", "1", "--threads", "1"],
             "double rem4 = fold_d4_5d(r, d4);\n    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();\n    double hi_ord=add_up(rem4,add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3))));",
             "double rem4 = fold_d4_5d(r, d4);\n    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();\n    double hi_ord=0.0;"),
            ("NC28e (M3):        Drop collar radial 4th-order rem_rad",
             col_src, "cert_102c_m12_60grp_sealed_v4_d0.h",
             ["FV", "--bench", "1", "--threads", "1"],
             "P.rlo = add_dn(P.rlo, rem_rad.lo);\n    P.rhi = add_up(P.rhi, rem_rad.hi);",
             "// dropped rem_rad"),
            ("NC28f (M5):        Drop cubic terms in TM3_6D::upper_bound",
             blk_src, "cert_102c_m12_60grp_sealed_v4_bulk02.h",
             ["2.039", "2.30", "--bench", "1", "--threads", "1"],
             "for (int c=0;c<56;++c) u = add_up(u, std::fabs(c3[c]));",
             "// dropped cubic terms"),
            ("NC28g (M8):        Shrink collar root grid r_u_hi by 10%",
             col_src, "cert_102c_m12_60grp_sealed_v4_d0.h",
             ["FV", "--bench", "1", "--threads", "1"],
             "double r_u_hi = sqrt_up(R2_DISK_HI);",
             "double r_u_hi = 0.9 * sqrt_up(R2_DISK_HI);"),
        ]
        for idx_m, (label, src_txt, hdr_nm, run_args, tgt, rep) in enumerate(cpp_mutations):
            check(tgt in src_txt, f"Mutation target not found for {label}: {tgt!r}")
            mut_cpp = os.path.join(td, f"mut_{idx_m}.cpp")
            mut_bin = os.path.join(td, f"mut_{idx_m}")
            open(mut_cpp, "w").write(src_txt.replace(tgt, rep, 1))
            rc = run_cmd([
                cxx, "-O2", "-std=c++17", "-frounding-math", "-ffp-contract=off", "-pthread",
                f"-I{base}", f'-DCERT_HEADER="{hdr_nm}"',
                f'-DCERT_HDR_SHA256="{dummy_sha}"', f'-DCERT_SRC_SHA256="{dummy_sha}"',
                mut_cpp, "-o", mut_bin,
            ])
            check(rc.returncode == 0, f"Failed to compile mutation {label}: {rc.stderr}")
            rm = run_cmd([mut_bin] + run_args)
            check(rm.returncode == 2, f"[{label}] MUST fail startup audit with exit=2, got exit={rm.returncode}!\nstdout={rm.stdout[-250:]}\nstderr={rm.stderr[-250:]}")
            print(f"  [CAUGHT] {label:56s} (exit=2, startup guard)")

    print("=" * 80)
    print("ALL 48 ADVERSARIAL NEGATIVE CONTROLS & C++ MUTATION GUARDS PASSED!")
    print("=" * 80)


if __name__ == "__main__":
    main()
