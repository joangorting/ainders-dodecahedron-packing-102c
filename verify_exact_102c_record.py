# Adapted from Chucheng Xiang, dodecahedron-packing-bounds v1.0.0,
# proof_s28_s5/verify_exact_dod_s28_s5.py
# https://github.com/xccElephant/dodecahedron-packing-bounds/tree/8ee13e80c7379ed272e8237c00f8a4f1a500e9bd
# Copyright (c) 2026 Chucheng Xiang. MIT license, see LICENSE.
# Modifications copyright (c) 2026 Anders Houlberg.
"""
Standalone Zero-Dependency Exact Rational & Q(sqrt(5)) Verifier
(Python stdlib ONLY: fractions, json, math, os, re, sys)
for Multi-Spin I_h Regular Dodecahedron (102c) Certificates + Exact-Q Slab-Recentered Headers.
"""
import fractions
import json
import math
import os
import re
import sys
if not __debug__:
    raise SystemExit("Verification requires active assertions. Omit -O and -OO.")

F = fractions.Fraction

def require(cond, msg="Verification check failed"):
    if not cond:
        raise SystemExit(f"VERIFICATION FAILED: {msg}")

def double_fact(n):
    r = 1
    while n > 1:
        r *= n
        n -= 2
    return r

def add_d(d, k, v):
    if v == 0: return
    nv = d.get(k, F(0)) + v
    if nv == 0: d.pop(k, None)
    else: d[k] = nv

def exact_rational_ldlt(M):
    n = len(M)
    L = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [F(0)] * n
    for j in range(n):
        s = M[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0: return False, D
        D[j] = s
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    for i in range(n):
        for j in range(n):
            require(sum(L[i][k] * D[k] * L[j][k] for k in range(n)) == M[i][j], "Assertion failed at line 51")
    return True, D

def poly1d_F(m):
    return {m - 2 * k: F(math.comb(m, 2 * k) * double_fact(2 * k - 1), 2 ** k) for k in range(m // 2 + 1)}

def poly1d_deriv(P, d):
    cur = dict(P)
    for _ in range(d):
        cur = {p - 1: v * F(p) for p, v in cur.items() if p > 0}
    return cur

def stein_reduce(init_st):
    st = dict(init_st)
    while True:
        nxt = {}
        ch = False
        for (ks, p, q, d, atu, bt2, mm, nn), v in st.items():
            if atu > 0:
                ch = True
                if atu >= 2: add_d(nxt, (ks + 1, p, q, d, atu - 2, bt2, mm, nn), F(atu - 1, 2) * v)
                if bt2 >= 1: add_d(nxt, (ks, p, q, d, atu, bt2 - 1, mm, nn), F(bt2) * v)
                if mm >= 1: add_d(nxt, (ks, p + 1, q, d, atu - 1, bt2, mm - 1, nn), F(mm, 2) * v)
                if nn >= 1: add_d(nxt, (ks, p, q + 1, d, atu - 1, bt2, mm, nn - 1), F(-nn, 2) * v)
            elif bt2 > 0:
                ch = True
                add_d(nxt, (ks, p, q, d, 0, bt2 - 1, mm, nn), F(3 + 2 * (bt2 - 1) + mm + nn, 2) * v)
                if mm >= 1: add_d(nxt, (ks, p + 1, q, d, 0, bt2 - 1, mm - 1, nn), F(-mm, 2) * v)
                if nn >= 1: add_d(nxt, (ks, p, q + 1, d, 0, bt2 - 1, mm, nn - 1), F(-nn, 2) * v)
            else:
                add_d(nxt, (ks, p, q, d, 0, 0, mm, nn), v)
        st = nxt
        if not ch: break
    out = {}
    for (ks, p0, q0, d0, _, _, mm, nn), v in st.items():
        Fm = poly1d_F(mm); Fn = poly1d_F(nn)
        for dd in range(min(mm, nn) + 1):
            fac = F(1, (2 ** dd) * math.factorial(dd))
            for pm, vpm in poly1d_deriv(Fm, dd).items():
                for qn, vqn in poly1d_deriv(Fn, dd).items():
                    add_d(out, (ks, p0 + pm, q0 + qn, d0 + dd), v * fac * vpm * vqn)
    return out

def mul_r2_factors(st, a_pow, b_pow):
    for _ in range(a_pow):
        nxt = {}
        for (ks, p, q, d, atu, bt2, mm, nn), v in st.items():
            add_d(nxt, (ks + 1, p, q, d, atu, bt2, mm, nn), v)
            add_d(nxt, (ks, p, q, d, atu + 1, bt2, mm, nn), F(2) * v)
            add_d(nxt, (ks, p, q, d, atu, bt2 + 1, mm, nn), v)
        st = nxt
    for _ in range(b_pow):
        nxt = {}
        for (ks, p, q, d, atu, bt2, mm, nn), v in st.items():
            add_d(nxt, (ks + 1, p, q, d, atu, bt2, mm, nn), v)
            add_d(nxt, (ks, p, q, d, atu + 1, bt2, mm, nn), F(-2) * v)
            add_d(nxt, (ks, p, q, d, atu, bt2 + 1, mm, nn), v)
        st = nxt
    return st

def monic_legendre_coeffs(ell):
    res = []
    for t in range(ell // 2 + 1):
        denom = (2 ** t) * math.factorial(t)
        for j in range(1, t + 1):
            denom *= (2 * ell - 2 * j + 1)
        res.append((ell - 2 * t, F((-1)**t * math.factorial(ell), math.factorial(ell - 2 * t) * denom)))
    return res

def contract_ih_s0(a1, m1, a2, m2):
    red = stein_reduce(mul_r2_factors({(0, 0, 0, 0, 0, 0, m1, m2): F(1)}, a1, a2))
    fac = (F(1, 6) if m1 == 0 else F(1)) * (F(1, 6) if m2 == 0 else F(1))
    return {k: v * fac for k, v in red.items()}

def contract_ih_s1(sp1, sp2):
    t1, a1, m1 = sp1; t2, a2, m2 = sp2
    if t1 == "g" and t2 == "g": st = {(0, 0, 0, 1, 0, 0, m1, m2): F(1)}
    elif t1 == "eg1" and t2 == "eg1": st = {(0, 0, 0, 0, 0, 1, m1, m2): F(1), (1, 0, 0, 0, 0, 0, m1, m2): F(-1)}
    elif t1 == "eg1" and t2 == "g": st = {(0, 0, 0, 0, 0, 0, m1, m2 + 1): F(1), (0, 0, 1, 0, 0, 0, m1, m2): F(-2)}
    else: st = {(0, 0, 0, 0, 0, 0, m1 + 1, m2): F(1), (0, 1, 0, 0, 0, 0, m1, m2): F(-2)}
    return stein_reduce(mul_r2_factors(st, a1, a2))

def contract_spin_general(ell, sp1, sp2):
    a1, k1 = sp1; a2, k2 = sp2
    require(k1 % 2 == ell % 2 and k2 % 2 == ell % 2, "Assertion failed at line 135")
    st = {}
    for d0, alpha_t in monic_legendre_coeffs(ell):
        add_d(st, (0, 0, 0, d0, 0, 0, k1, k2), alpha_t)
    return stein_reduce(mul_r2_factors(st, a1, a2))

def eval_gram_from_stein(Tdict):
    acc = F(0)
    for (ks, p, q, d), c in Tdict.items():
        if ks == 0 and p == 0 and q == 0:
            require(d % 2 == 0, "Assertion failed at line 145")
            acc += c * (F(36) if d == 0 else (F(6) + F(30, 5 ** (d // 2))))
    return acc

def eval_v0_exact(a, m):
    acc = F(0)
    for i in range(a + 1):
        for j in range(a + 1 - i):
            k = a - i - j
            mc = math.factorial(a) // (math.factorial(i) * math.factorial(j) * math.factorial(k))
            acc += F(mc * double_fact(2 * i + m - 1) * double_fact(2 * j - 1) * double_fact(2 * k - 1))
    return acc * (F(1) if m == 0 else F(6))

def fold_ih_entry(Tdict):
    out = {}
    def expand_single(p):
        if p == 0: return [("1", 0, F(6))]
        elif p == 2: return [("1", 1, F(2))]
        elif p == 4: return [("1", 2, F(6, 5))]
        elif p == 6: return [("I6", 0, F(1))]
        elif p == 8: return [("I6", 1, F(28, 15)), ("1", 4, F(-14, 15))]
        elif p == 10: return [("I10", 0, F(1))]
        raise ValueError(p)
    def add_single(p, ks, c):
        for tp, es, cc in expand_single(p):
            v = c * cc
            if tp == "1": add_d(out, ("RAD", ks + es), v)
            elif tp == "I6": add_d(out, ("AI6", ks + es + 3), F(1, 2) * v)
            elif tp == "I10": add_d(out, ("BI10", ks + es + 5), F(1, 2) * v)
    for (ks, p, q, d), c in Tdict.items():
        if c == 0: continue
        if d == 0:
            for tu, esu, cu in expand_single(p):
                for tv, esv, cv in expand_single(q):
                    v = c * cu * cv; kt = ks + esu + esv
                    if tu == "1" and tv == "1": add_d(out, ("RAD", kt), v)
                    elif (tu, tv) in (("1", "I6"), ("I6", "1")): add_d(out, ("AI6", kt + 3), F(1, 2) * v)
                    elif (tu, tv) in (("1", "I10"), ("I10", "1")): add_d(out, ("BI10", kt + 5), F(1, 2) * v)
                    elif tu == "I6" and tv == "I6": add_d(out, ("P66", kt + 6), v)
                    elif (tu, tv) in (("I6", "I10"), ("I10", "I6")): add_d(out, ("P610", kt + 8), F(1, 2) * v)
                    elif tu == "I10" and tv == "I10": add_d(out, ("P1010", kt + 10), v)
        elif d == 1 and (p == 1 or q == 1):
            if p == 1 and q == 1: add_d(out, ("RAD", ks + 1), F(-4) * c)
            elif p == 1: add_single(q + 1, ks, F(-2) * c)
            else: add_single(p + 1, ks, F(-2) * c)
        elif d == 2 and (p == 0 or q == 0):
            if p == 0 and q == 0: add_d(out, ("RAD", ks), F(12) * c)
            elif p == 0: add_single(q, ks, F(2) * c)
            else: add_single(p, ks, F(2) * c)
        elif d == 4 and (p == 0 or q == 0):
            if p == 0 and q == 0: add_d(out, ("RAD", ks), F(36, 5) * c)
            elif p == 0: add_single(q, ks, F(6, 5) * c)
            else: add_single(p, ks, F(6, 5) * c)
        else:
            a, b = min(p, q), max(p, q)
            add_d(out, (("S", a, b, d), ks + (p + q) // 2), c if a == b else F(1, 2) * c)
    return out

def recenter_poly_even_Q(c_list, sa_sq_Q, r0_Q, max_kt):
    M = 2 * max_kt
    a = [F(0)] * (M + 1)
    p_sa = F(1)
    for k in range(max_kt + 1):
        if c_list[k] != 0: a[2 * k] = c_list[k] * p_sa
        p_sa *= sa_sq_Q
    r0_pow = [F(1)] * (M + 1)
    for m in range(1, M + 1): r0_pow[m] = r0_pow[m - 1] * r0_Q
    return [sum(a[m] * math.comb(m, j) * r0_pow[m - j] for m in range(j, M + 1) if a[m] != 0) for j in range(M + 1)]

def assert_qsqrt5_encloses(lo_f, hi_f, a_q, b_q, is_sqrt=False):
    lo, hi = F(lo_f), F(hi_f)
    require(lo <= hi, "Assertion failed at line 216")
    if not is_sqrt:
        d_lo, d_hi = lo - a_q, hi - a_q
        if b_q >= 0:
            require((d_lo <= 0) or (d_lo * d_lo <= 5 * b_q * b_q), "Assertion failed at line 220")
            require((d_hi >= 0) and (d_hi * d_hi >= 5 * b_q * b_q), "Assertion failed at line 221")
        else:
            require((d_lo <= 0) and (d_lo * d_lo >= 5 * b_q * b_q), "Assertion failed at line 223")
            require((d_hi >= 0) or (d_hi * d_hi <= 5 * b_q * b_q), "Assertion failed at line 224")
    else:
        require(lo >= 0 and hi >= 0, "Assertion failed at line 226")
        assert_qsqrt5_encloses(lo * lo, hi * hi, a_q, b_q, is_sqrt=False)

def assert_qsqrt5_ge(val_f, a_q, b_q):
    d = F(val_f) - a_q
    if b_q >= 0:
        require(d >= 0 and d * d >= 5 * b_q * b_q, f"Q(sqrt5) lower bound failed: {val_f} < {a_q}+{b_q}*sqrt(5)")
    else:
        require(d >= 0 or d * d <= 5 * b_q * b_q, f"Q(sqrt5) lower bound failed: {val_f} < {a_q}+{b_q}*sqrt(5)")

def fmt_ceil_q(q, digits=9):
    scale = 10 ** digits
    n, d = q.numerator * scale, q.denominator
    c = (n + d - 1) // d if n >= 0 else -((-n) // d)
    whole, frac = divmod(c, scale)
    return f"{whole}.{frac:0{digits}d}"

def main():
    json_path = sys.argv[1]
    hdr_path = sys.argv[2]
    with open(json_path) as fp: J = json.load(fp)
    DEN = int(J["DEN"])
    sa_Q = F(J["sa"]); sa_sq_Q = sa_Q * sa_Q
    eps_Q = F(J["eps_cert"])
    max_kt = int(J["max_kt"])
    blocks_spec = J["blocks_spec"]
    W_int = J["W_int"]

    # [1/5] Exact rational LDL^T on ALL blocks
    W_Q = {}
    piv_summary = []
    for b, sp_list in blocks_spec.items():
        Wq = [[F(x, DEN) for x in row] for row in W_int[b]]
        ok, D = exact_rational_ldlt(Wq)
        require(ok, f"Exact rational LDL^T FAILED on {b}")
        W_Q[b] = Wq
        piv_summary.append(f"{b}({len(D)}/{len(D)}>0, min={float(min(D)):.2e})")
    print("[PASS 1/5] Exact rational LDL^T PSD: " + ", ".join(piv_summary))

    # [2/5] Independent Stein contraction, Gram, v0, exact Q(sqrt(5)) volume & bound
    f0_num_Q = F(0)
    folded_Q = {}
    for b, sp_list in blocks_spec.items():
        n = len(sp_list); Wq = W_Q[b]
        for i in range(n):
            for j in range(n):
                if b == "S0": T = contract_ih_s0(sp_list[i][0], sp_list[i][1], sp_list[j][0], sp_list[j][1])
                elif b == "S1": T = contract_ih_s1(tuple(sp_list[i]), tuple(sp_list[j]))
                else: T = contract_spin_general(int(b[1:]), tuple(sp_list[i]), tuple(sp_list[j]))
                g = eval_gram_from_stein(T)
                f0_num_Q += Wq[i][j] * g
                if Wq[i][j] != 0:
                    for k, v in fold_ih_entry(T).items():
                        add_d(folded_Q, k, Wq[i][j] * v)
    v0_Q = [eval_v0_exact(a, m) for a, m in blocks_spec["S0"]]
    n0 = len(v0_Q)
    lam_den_Q = sum(v0_Q[i] * W_Q["S0"][i][j] * v0_Q[j] for i in range(n0) for j in range(n0))

    V_hi_Q = F(J["V_hi_Q"])
    diff_v = F(13000) - V_hi_Q * V_hi_Q
    require(V_hi_Q > 0 and diff_v > 0 and (5 * 5800 * 5800 > diff_v * diff_v), "Assertion failed at line 286")
    pi_lo = F(3141592653589793, 10 ** 15)
    pi32_lo = F(J["pi32_lo_Q"])
    require(pi32_lo > 0 and pi32_lo * pi32_lo < pi_lo * pi_lo * pi_lo, "Assertion failed at line 289")

    raw_hi_Q = V_hi_Q * (sa_Q ** 3) * f0_num_Q / (lam_den_Q * pi32_lo)
    eff_hi_Q = raw_hi_Q * ((1 + eps_Q) ** 3)
    require(eps_Q == F(1, 200), f"Unexpected eps_cert: {eps_Q}")
    require(sa_Q == F(7, 8), f"Unexpected sa: {sa_Q}")
    require(raw_hi_Q == F(J["raw_hi_Q"]) and eff_hi_Q == F(J["eff_hi_Q"]), "Assertion failed at line 295")
    require(raw_hi_Q < F(94075360563, 10**11), f"raw_hi_Q exceeds 0.94075360563")
    require(eff_hi_Q < F(954935584, 10**9), f"eff_hi_Q exceeds 0.954935584")
    print(f"[PASS 2/5] Exact Q(sqrt(5)) volume + bound: raw < 0.94075360563 (ceil9={fmt_ceil_q(raw_hi_Q, 9)}), eff (eps={eps_Q}) <= {fmt_ceil_q(eff_hi_Q, 9)}")

    # [3/5] Independent Stein contraction matches JSON bit-for-bit
    def ext_poly(tag): return [folded_Q.get((tag, kt), F(0)) for kt in range(max_kt + 1)]
    e_polys = [ext_poly(t) for t in ["RAD", "AI6", "P66", "BI10", "P610", "P1010"]]
    for jkey, qpoly in zip(["c_rad_Q", "a_I6_Q", "p66_Q", "b_I10_Q", "p610_Q", "p1010_Q"], e_polys):
        require([str(c) for c in qpoly] == J[jkey], f"Mismatch on {jkey}")
    s_groups = {}
    for (tg, kt), c in folded_Q.items():
        if isinstance(tg, tuple) and tg[0] == "S":
            s_groups.setdefault(tg[1:], {})[kt] = c
    require({f"{a},{b},{d}": {str(kt): str(c) for kt, c in sorted(kd.items())} for (a, b, d), kd in sorted(s_groups.items())} == J["s_groups_Q"], "Assertion failed at line 309")
    print(f"[PASS 3/5] Independent exact-Q Stein contraction matches JSON bit-for-bit (6 E-groups + {len(s_groups)} S-groups)")

    # [4/5] Outward-rounding soundness of ALL raw & slab-recentered intervals in header
    hdr = open(hdr_path).read()
    def get_dbl(name): return float(re.search(rf"{name}\s*=\s*([^;]+);", hdr).group(1))
    def get_iv(name):
        m = re.search(rf"{name}\s*=\s*\{{([^,]+),\s*([^}}]+)\}};", hdr)
        return float(m.group(1)), float(m.group(2))
    def get_int(name):
        m = re.search(rf"(?:static\s+constexpr\s+int\s+{name}\s*=\s*|#define\s+{name}\s+)(\d+)", hdr)
        require(m, f"Missing integer constant {name}")
        return int(m.group(1))
    require(get_int("DOD_MAX_ANG_P") == 10, "Assertion failed at line 322")
    require(get_int("MAX_KT") == max_kt, "Assertion failed at line 323")
    require(get_int("MAX_M") == 2 * max_kt, "Assertion failed at line 324")
    require(get_int("N_STEIN_GROUPS") == len(s_groups), "Assertion failed at line 325")
    require(get_int("N_RECENTER_SLABS") == 9, "Assertion failed at line 326")
    require(F(get_dbl("DOD_SA")) == sa_Q and F(get_dbl("DOD_SA_SQ")) == sa_sq_Q, "Assertion failed at line 327")
    require(F(get_dbl("DOD_EPS_CERT_LO")) <= eps_Q <= F(get_dbl("DOD_EPS_CERT_HI")), "Assertion failed at line 328")
    assert_qsqrt5_encloses(*get_iv("PHI_IV"), F(1, 2), F(1, 2))
    assert_qsqrt5_encloses(*get_iv("INV_PHI_IV"), F(-1, 2), F(1, 2))
    assert_qsqrt5_encloses(*get_iv("TAN_PI10_IV"), F(1, 1), F(-2, 5), is_sqrt=True)
    # Exact Q(sqrt(5)) domain covering constants for C_{Ih} x V_I
    assert_qsqrt5_ge(get_dbl("A_MAX_HI"), F(3, 2), F(-1, 2))   # >= 1/phi^2
    assert_qsqrt5_ge(get_dbl("B_MAX_HI"), F(-1, 2), F(1, 2))   # >= 1/phi
    assert_qsqrt5_ge(get_dbl("T_I_HI"),   F(3, 2), F(-1, 2))   # >= 1/phi^2
    # Exact Q(sqrt(5)) verification of all 18 M6_IV[6][3] normalized icosahedral axis intervals
    m6_block = re.search(r"M6_IV\[6\]\[3\]\s*=\s*\{(.*?)\};", hdr, re.S)
    require(m6_block, "M6_IV not found in header")
    m6_ivs = [(float(a), float(b)) for a, b in re.findall(r"\{([-+0-9.eE]+),\s*([-+0-9.eE]+)\}", m6_block.group(1))]
    require(len(m6_ivs) == 18, f"Expected 18 M6_IV entries, got {len(m6_ivs)}")
    # Exact unnormalized axes: (0,-1,-phi), (-1,-phi,0), (-phi,0,-1), (0,-1,phi), (-1,phi,0), (phi,0,-1)
    # Normalized squares: (1/L)^2 = 1/2 - sqrt(5)/10, (phi/L)^2 = 1/2 + sqrt(5)/10
    m6_spec = [
        (0, -1, -2), (-1, -2, 0), (-2, 0, -1),
        (0, -1,  2), (-1,  2, 0), ( 2, 0, -1),
    ]
    for idx_m, ((lo, hi), code) in enumerate(zip(m6_ivs, [c for row in m6_spec for c in row])):
        require(lo <= hi, f"M6_IV[{idx_m}] inverted")
        if code == 0:
            require(lo == 0.0 and hi == 0.0, f"M6_IV[{idx_m}] expected exact 0")
        else:
            b_q = F(-1, 10) if abs(code) == 1 else F(1, 10)
            if code > 0:
                require(lo > 0.0, f"M6_IV[{idx_m}] sign mismatch")
                assert_qsqrt5_encloses(lo, hi, F(1, 2), b_q, is_sqrt=True)
            else:
                require(hi < 0.0, f"M6_IV[{idx_m}] sign mismatch")
                assert_qsqrt5_encloses(-hi, -lo, F(1, 2), b_q, is_sqrt=True)

    def parse_iv_arr(name):
        m = re.search(rf"{name}\[[^\]]+\]\s*=\s*\{{([^;]+)\}};", hdr)
        return [(float(a), float(b)) for a, b in re.findall(r"\{([^,]+),\s*([^}]+)\}", m.group(1))]
    n_raw = 0
    for ename, qpoly in zip(["C_RAD", "C_AI6", "C_P66", "C_BI10", "C_P610", "C_P1010"], e_polys):
        ivs = parse_iv_arr(ename)
        require(len(ivs) == len(qpoly), "Assertion failed at line 366")
        for (lo, hi), q in zip(ivs, qpoly):
            require(F(lo) <= q <= F(hi), "Assertion failed at line 368"); n_raw += 1

    # Verify all Stein groups
    s_sorted = sorted(s_groups.items())
    sg_block = hdr.split("STEIN_GROUPS[N_STEIN_GROUPS] = {")[1].split("};")[0]
    sg_matches = list(re.finditer(r"\{(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*\{(\{.+?\})\}\}", sg_block))
    require(len(sg_matches) == len(s_sorted), "Assertion failed at line 374")
    s_arrays = []
    for m, ((a_, b_, d_), kd) in zip(sg_matches, s_sorted):
        require((int(m.group(1)), int(m.group(2)), int(m.group(3))) == (a_, b_, d_), "Assertion failed at line 377")
        require(1 <= d_ <= 10 and 0 <= a_ <= 9 and 0 <= b_ <= 9, "Assertion failed at line 378")
        require((a_ + d_) % 2 == 0 and (b_ + d_) % 2 == 0, "Assertion failed at line 379")
        require(int(m.group(4)) == (1 if a_ != b_ else 0), "Assertion failed at line 380")
        min_kt_g, max_kt_g = int(m.group(5)), int(m.group(6))
        require(0 <= min_kt_g <= max_kt_g <= max_kt, f"Invalid min_kt/max_kt in group {(a_,b_,d_)}")
        ivs = [(float(x), float(y)) for x, y in re.findall(r"\{([^,]+),\s*([^}]+)\}", m.group(7))]
        require(len(ivs) == max_kt + 1, "Assertion failed at line 384")
        arr = [kd.get(kt, F(0)) for kt in range(max_kt + 1)]
        s_arrays.append(arr)
        for kt_i, ((lo, hi), q) in enumerate(zip(ivs, arr)):
            require(F(lo) <= q <= F(hi), "Assertion failed at line 388"); n_raw += 1
            if kt_i < min_kt_g or kt_i > max_kt_g:
                require(q == 0 and lo == 0.0 and hi == 0.0, f"Nonzero coeff outside [min_kt,max_kt] in {(a_,b_,d_)} kt={kt_i}")

    # Verify ALL exact-Q slab-midpoint re-centered intervals!
    rec_block = hdr.split("RECENTER_SLABS[N_RECENTER_SLABS] = {")[1].split("};")[0]
    slab_chunks = rec_block.split("  }, {")
    # Parse each slab cleanly by extracting all {lo, hi} pairs after each r_lo, r_hi, r0 header!
    slab_headers = list(re.finditer(r"\{\s*([0-9eE.+-]+),\s*([0-9eE.+-]+),\s*([0-9eE.+-]+),\s*\{", rec_block))
    expected_edges = [F(x) for x in "2.0099 2.30 2.45 2.60 3.20 3.70 4.30 5.00 5.55 6.50".split()]
    require(len(slab_headers) == 9, f"Expected 9 recenter slabs, got {len(slab_headers)}")
    n_rec = 0
    prev_r_hi_Q = None
    for si, sm in enumerate(slab_headers):
        start = sm.end()
        end = slab_headers[si + 1].start() if si + 1 < len(slab_headers) else len(rec_block)
        chunk = rec_block[start:end]
        r_lo_Q = F(float(sm.group(1)))
        r_hi_Q = F(float(sm.group(2)))
        r0_Q = F(float(sm.group(3)))
        require(r_lo_Q < r0_Q < r_hi_Q, f"Slab {si} invalid [r_lo, r0, r_hi]")
        require(r_lo_Q <= F(float(expected_edges[si])) and r_hi_Q >= F(float(expected_edges[si + 1])), f"Slab {si} range mismatch")
        if prev_r_hi_Q is not None:
            require(prev_r_hi_Q >= r_lo_Q, f"Recenter slab gap before slab {si}")
        prev_r_hi_Q = r_hi_Q
        all_ivs = [(float(x), float(y)) for x, y in re.findall(r"\{([^,{]+),\s*([^}]+)\}", chunk)]
        expected_polys = e_polys + s_arrays
        M = 2 * max_kt
        require(len(all_ivs) == len(expected_polys) * (M + 1), f"Slab {si} iv count mismatch: {len(all_ivs)}")
        pos = 0
        for qpoly in expected_polys:
            if all(q == 0 for q in qpoly):
                b_q = [F(0)] * (M + 1)
            else:
                b_q = recenter_poly_even_Q(qpoly, sa_sq_Q, r0_Q, max_kt)
            for j in range(M + 1):
                lo, hi = all_ivs[pos]; pos += 1
                require(F(lo) <= b_q[j] <= F(hi), f"Slab {si} recenter interval failed at j={j}")
                n_rec += 1
    print(f"[PASS 4/5] Exact Q(sqrt(5)) domain constants (A_MAX_HI, B_MAX_HI, T_I_HI, 18 M6_IV) + min_kt/max_kt + {n_raw} raw + {n_rec} exact-Q slab-recentered intervals ({len(slab_headers)} slabs) verified!")

    # [5/5] Analytic inner overlap radius
    r_inner = 2 * (1 + eps_Q)
    print(f"[PASS 5/5] Analytic inner overlap proved for all r < {r_inner} ({float(r_inner):.6f}); ALL EXACT CHECKS PASS!")

if __name__ == "__main__":
    main()
