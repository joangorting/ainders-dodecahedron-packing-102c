# Adapted from Chucheng Xiang, dodecahedron-packing-bounds v1.0.0,
# proof_s28_s5/verify_shards_dod_s28_s5.py
# https://github.com/xccElephant/dodecahedron-packing-bounds/tree/8ee13e80c7379ed272e8237c00f8a4f1a500e9bd
# Copyright (c) 2026 Chucheng Xiang. MIT license, see LICENSE.
# Modifications copyright (c) 2026 Anders Houlberg.
"""
Standalone Zero-Dependency Exact Rational IEEE-754 Hex Slab-Coverage & Provenance Verifier
(Python stdlib ONLY: fractions, hashlib, json, os, re, sys)
for the 10-Slab Zero-FMA FE_UPWARD Exact-Q Slab-Recentered 102c Proof.

Usage:
  python3 -I verify_shards_102c.py cert_102c_record.json logs_sub955 [cert_102c_turbo_sub955.h] [certify_102c_tm3.cpp]
"""
import fractions
import hashlib
import json
import os
import re
import sys

if not __debug__:
    raise SystemExit("Verification requires active assertions. Omit -O and -OO.")

F = fractions.Fraction

PLANNED_EDGES = [F(x) for x in "2.0099 2.30 2.45 2.60 3.20 3.70 4.30 5.00 5.55 6.50".split()]


def require(cond, msg="Verification check failed"):
    if not cond:
        raise SystemExit(f"VERIFICATION FAILED: {msg}")


def sha256_file(path):
    with open(path, "rb") as fp:
        return hashlib.sha256(fp.read()).hexdigest()


def hex_to_frac(h):
    m = re.fullmatch(r"0x([01])(?:\.([0-9a-f]{1,13}))?p([+-][0-9]{1,4})", h)
    require(m is not None, f"Invalid nonnegative binary64 hex literal: {h}")
    a, b, p = m.groups()
    b = b or ""
    p = int(p)
    require(-1022 <= p <= 1023 and (a == "1" or p == -1022 or (p == 0 and not b)), f"Invalid binary64 exponent: {h}")
    return int(a + b, 16) * (F(2) ** (p - 4 * len(b)))


def main():
    if len(sys.argv) < 3:
        raise SystemExit("Usage: verify_shards_102c.py <cert_json> <log_dir> [header_h] [source_cpp]")
    cert_json = sys.argv[1]
    log_dir = sys.argv[2]
    base_dir = os.path.dirname(os.path.abspath(cert_json))
    hdr_path = sys.argv[3] if len(sys.argv) >= 4 else os.path.join(base_dir, "cert_102c_turbo_sub955.h")
    src_path = sys.argv[4] if len(sys.argv) >= 5 else os.path.join(base_dir, "certify_102c_tm3.cpp")

    require(os.path.isfile(cert_json), f"Missing cert JSON: {cert_json}")
    require(os.path.isfile(hdr_path), f"Missing header: {hdr_path}")
    require(os.path.isfile(src_path), f"Missing C++ source: {src_path}")

    live_json_sha = sha256_file(cert_json)
    live_hdr_sha = sha256_file(hdr_path)
    live_src_sha = sha256_file(src_path)

    with open(cert_json) as fp:
        J = json.load(fp)
    eps_Q = F(J["eps_cert"])
    require(eps_Q == F(1, 200), f"Unexpected epsilon: {eps_Q}")
    r_inner_Q = F(2) * (1 + eps_Q)

    prov_path = os.path.join(log_dir, "RUN_PROVENANCE.json")
    require(os.path.isfile(prov_path), f"Missing RUN_PROVENANCE.json in {log_dir}")
    with open(prov_path) as fp:
        prov = json.load(fp)
    require(prov["cert_json_sha256"] == live_json_sha, "RUN_PROVENANCE cert_json_sha256 mismatch")
    require(prov["cert_header_sha256"] == live_hdr_sha, "RUN_PROVENANCE cert_header_sha256 mismatch")
    require(prov["cert_source_sha256"] == live_src_sha, "RUN_PROVENANCE cert_source_sha256 mismatch")
    require(prov["fma_audit_count"] == 0, f"Nonzero FMA audit count: {prov['fma_audit_count']}")
    require(int(prov["fma_audit_parsed_insns"]) > 1000, "Suspiciously small FMA instruction count")
    require(re.fullmatch(r"[0-9a-f]{64}", prov["binary_sha256"]) is not None, "Invalid binary_sha256 in RUN_PROVENANCE.json")

    slabs = []
    for k in range(10):
        fname = f"slab_{k}.log"
        p = os.path.join(log_dir, fname)
        require(os.path.isfile(p), f"Missing slab log: {p}")
        require(fname in prov["slabs"], f"Missing {fname} in RUN_PROVENANCE.json")
        require(prov["slabs"][fname]["sha256"] == sha256_file(p), f"{fname} SHA-256 mismatch vs RUN_PROVENANCE.json")
        require(prov["slabs"][fname]["exit_code"] == 0, f"{fname} nonzero exit code in RUN_PROVENANCE.json")

        txt = open(p, encoding="ascii").read()
        lines = txt.splitlines()
        require(len(lines) == 4, f"Expected exactly 4 lines in {p}, got {len(lines)}")
        require(lines[0].startswith("SOUNDNESS AUDIT PASS (1000 finite + 1000 TAIL_TAU = 2000 randomized 6D points"), f"Audit line mismatch in {p}")

        expected_mode = "SLAB" if k < 9 else "TAIL_TAU"
        if k < 9:
            m_hex = re.fullmatch(r"COVERED_R_HEX=\[([^,]+),\s*([^\]]+)\]\s+\([^\r\n]+\)", lines[1])
            require(m_hex is not None, f"Malformed COVERED_R_HEX line in {p}")
            r_lo_Q = hex_to_frac(m_hex.group(1))
            r_hi_Q = hex_to_frac(m_hex.group(2))
            require(0 < r_lo_Q < r_hi_Q, f"Bad radial order in {p}")
            hex_str = f"[{m_hex.group(1)}, {m_hex.group(2)}]"
        else:
            m_hex = re.fullmatch(r"COVERED_TAU_HEX=\[([^,]+),\s*([^\]]+)\]\s+\([^\r\n]+\)", lines[1])
            require(m_hex is not None, f"Malformed COVERED_TAU_HEX line in {p}")
            t_lo_Q = hex_to_frac(m_hex.group(1))
            t_hi_Q = hex_to_frac(m_hex.group(2))
            require(t_lo_Q == 0 and t_hi_Q > 0, f"Tail must start at tau=0 in {p}")
            r_lo_Q = F(1) / t_hi_Q
            r_hi_Q = None
            hex_str = f"[{m_hex.group(1)}, {m_hex.group(2)}]"

        m_res = re.fullmatch(
            expected_mode
            + r"\s+\[[0-9., ]+\]\s+\((\d+)/(\d+) roots, shard 0/1, ([1-9]\d*) threads\):\s+"
            + r"wall=([0-9.]+)s \(est_full=[0-9.]+s\) \| nodes=(\d+) \([0-9.]+/s\) maxD=(\d+) \| "
            + r"neg=(\d+) ov=(\d+) skip=(\d+) dom=(\d+) uncert=(\d+) -> (PASS|FAIL|PARTIAL|CAPPED)",
            lines[2],
        )
        require(m_res is not None, f"Malformed or partial result line in {p}: {lines[2]}")
        r_run, r_tot, n_thr = int(m_res.group(1)), int(m_res.group(2)), int(m_res.group(3))
        wall, nodes, maxd = float(m_res.group(4)), int(m_res.group(5)), int(m_res.group(6))
        neg, ov, skip, dom, uncert, status = (
            int(m_res.group(7)), int(m_res.group(8)), int(m_res.group(9)),
            int(m_res.group(10)), int(m_res.group(11)), m_res.group(12),
        )
        require(r_run == r_tot == 576, f"Incomplete roots in {p}: {r_run}/{r_tot}")
        require(uncert == 0 and status == "PASS", f"Slab {k} FAILED: uncert={uncert}, status={status}")
        require(2 <= maxd <= 56, f"Invalid maxD={maxd} in {p}")
        leaves = neg + ov + dom
        require(nodes >= 2304, f"Trivial/zero node count in {p}: {nodes}")
        require(0 <= skip <= leaves - 4 * r_run, f"Invalid skip={skip} in {p}")
        require(nodes + dom == 2 * leaves - 4 * r_run, f"Full binary tree identity failed in {p}")
        require(k < 9 or (ov == 0 and skip == 0), f"Unexpected overlap/skip on tail in {p}")

        m_prov = re.fullmatch(
            r"PROVENANCE: header=(\S+) hdr_sha256=([0-9a-f]{64}) src_sha256=([0-9a-f]{64})",
            lines[3],
        )
        require(m_prov is not None, f"Missing or malformed PROVENANCE line in {p}")
        require(m_prov.group(2) == live_hdr_sha, f"Header SHA-256 mismatch in {p}: {m_prov.group(2)} != {live_hdr_sha}")
        require(m_prov.group(3) == live_src_sha, f"Source SHA-256 mismatch in {p}: {m_prov.group(3)} != {live_src_sha}")

        require(0 < r_lo_Q <= PLANNED_EDGES[k], f"Slab {k} starts after planned edge {PLANNED_EDGES[k]}")
        if k < 9:
            require(PLANNED_EDGES[k + 1] <= r_hi_Q, f"Slab {k} ends before planned edge {PLANNED_EDGES[k + 1]}")

        slabs.append({
            "k": k, "mode": expected_mode, "hex": hex_str, "r_lo": r_lo_Q, "r_hi": r_hi_Q,
            "wall": wall, "nodes": nodes, "maxD": maxd, "neg": neg, "ov": ov, "skip": skip, "dom": dom,
            "threads": n_thr,
        })

    prev_hi = r_inner_Q
    tot_nodes = 0; tot_wall = 0.0; max_d = 0
    tot_neg = tot_ov = tot_skip = tot_dom = 0
    print("=== EXACT RATIONAL ZERO-ULP-GAP SLAB CHAIN & PROVENANCE VERIFICATION ([0, +inf)) ===")
    print(f"  Certificate    : {os.path.basename(cert_json)} (sha256={live_json_sha[:16]}...)")
    print(f"  Header         : {os.path.basename(hdr_path)} (sha256={live_hdr_sha[:16]}...)")
    print(f"  C++ Source     : {os.path.basename(src_path)} (sha256={live_src_sha[:16]}...)")
    print(f"  Binary         : sha256={prov['binary_sha256'][:16]}... (FMA=0, {prov['fma_audit_parsed_insns']} insns, {prov['arch']})")
    print(f"  Inner Analytic : [0, {float(r_inner_Q):.9f})  (exact Q: {r_inner_Q})")
    for s in slabs:
        overlap = prev_hi - s["r_lo"]
        require(overlap >= 0, f"GAP DETECTED before Slab {s['k']}: prev_hi={prev_hi}, r_lo={s['r_lo']}!")
        r_hi_disp = "+inf" if s["r_hi"] is None else f"{float(s['r_hi']):.9f}"
        print(
            f"  Slab {s['k']} ({s['mode']:8s}): r in [{float(s['r_lo']):.9f}, {r_hi_disp:>11s}] | hex={s['hex']} | "
            f"Q-overlap={float(overlap):+.3e} | nodes={s['nodes']:10d} | maxD={s['maxD']:2d} | wall={s['wall']:7.2f}s -> PASS"
        )
        prev_hi = s["r_hi"]
        tot_nodes += s["nodes"]; tot_wall += s["wall"]; max_d = max(max_d, s["maxD"])
        tot_neg += s["neg"]; tot_ov += s["ov"]; tot_skip += s["skip"]; tot_dom += s["dom"]

    require(prev_hi is None, "Final slab did not extend to +inf")
    tot_terminals = tot_neg + tot_ov + tot_dom
    print(f"\n[ALL 10/10 SLABS PASS] Aggregate radial log chain covers [0, +inf) with bound witness/source/header/log hashes (binary hash recorded only).")
    print(f"  Note: Sign decisions on individual boxes are established by executing the audited binary.")
    print(f"  Logged B&B nodes (excl. dom) : {tot_nodes:,} (maxD={max_d} < 56, uncert=0)")
    print(f"  Terminal boxes (neg+ov+dom)  : {tot_terminals:,} (neg={tot_neg:,}, ov={tot_ov:,}, dom={tot_dom:,})")
    print(f"  Internal heuristic splits    : skip={tot_skip:,}")
    print(f"  Total logged wall time       : {tot_wall:.2f}s ({tot_wall/60.0:.2f} min)")


if __name__ == "__main__":
    main()
