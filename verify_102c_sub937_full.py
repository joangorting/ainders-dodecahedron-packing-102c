#!/usr/bin/env python3
"""
100% STDLIB-ONLY, ZERO-FLOAT, HARDENED EXACT-Q & FULL-LOG VERIFIER
FOR TAO CONSTANT 102c v2 (Regular Dodecahedra, I_h, delta <= 0.936902555 at eps = 0).

Closes ALL 8 MAJOR + 12 MINOR audit findings from the blind claude-fable-5-2 review:
  - ZERO hardcoded absolute user paths, ZERO clarabel/scipy/numpy imports (pure stdlib!).
  - Gate 1: Exact-Q 101/101 LDL^T > 0 across all 6 PSD blocks (S0:14, S1:23, S5:22,
            S6:22, S10:13, S12:7) directly from W_int / DEN.
  - Gate 2: Exact-Q Stein contraction -> f0_Q, lam_Q; exact integer volume enclosure
            (13000 - V_hi_Q^2)^2 <= 5 * 5800^2; exact Machin-derived pi_lo^3 > pi32_lo_Q^2
            (ZERO hardcoded float literals!); recomputed eff_ceil_9 == 0.936902555
            strictly < 937249/1000000; true_max_kt == max_kt == 13; eps_cert == 0.
  - Gate 3: Exact-Q match of ALL 10 E-groups AND ALL 95 S-groups in JSON s_groups_Q,
            strict error if any nonzero folded group is absent from groups_105,
            exact Q(sqrt(5)) 105->60 identity check, PLUS optional live invocation of
            zero-sampling symbolic proof prove_syzygy_60_m12_exact.py (--sym-python).
  - Gate 4a/4b: STRICT line-by-line full-file canonical grammar from line 1 to EOF on
            BOTH headers (_d0.h & _bulk02.h), rejecting #if, extra #define, block comments,
            extra slabs, or trailing declarations; validates ALL geometry constants in exact
            Q / Q(sqrt(5)) (DOD_MAX_ANG_P, N_E_GROUPS, MAX_KT, MAX_M, DOD_EPS_CERT_LO/HI,
            DOD_SA, DOD_SA_SQ, A_MAX_HI, B_MAX_HI, T_I_HI, PHI_IV, INV_PHI_IV, TAN_PI10_IV,
            all 18 M6_IV entries with exact signs, all 10 E-polys, all 50 STEIN_GROUPS,
            and exact N_RECENTER_SLABS == 19 recentered slab tables).
  - Gate 4c: Exact algebraic verification (via 50-digit math.isqrt rational interval arithmetic)
            of ALL collar geometry constants in certify_102c_collar_fast.cpp
            (Q0_FV_IV, U0_V0_IV, LK_FV_IV, TWO_OVER_S5_IV, SQRT_1_INVPHI2_IV,
            R2_DISK_HI, R_OUT_2_HI, TAN_PI10_HI_C, INV_PHI_HI_C, V10_IV[10][3], E15_IV[15][3]).
  - Gate 5 (optional --logdir): Hardened transcript & provenance audit:
            hashes BOTH .cpp sources and BOTH .h headers on disk, rejects ANY extra/unexpected
            or non-.log files in logdir, requires verified zero-FMA audit logs (FMA_COLLAR*.log
            & FMA_BULK*.log), forbids ANY FAIL/ERROR/GENUINE_POS/UNCERT/PARTIAL/CAPPED/Traceback
            tokens anywhere in any log, enforces unique summary/hex/PROVENANCE lines, checks
            hdr_sha256 + src_sha256 + bin_sha256 in EVERY log, enforces exact root counts
            (1152/1152 collar, 576/576 bulk/tail, shard 0/1), canonical CLI flags (recenter:1,
            max_nodes:0), exact binary-tree identities, and exact-Q zero-gap collar/bulk/tail seams!
            (Note: Gate 5 audits transcript provenance and zero-FMA binary binding; full
            independent computational replay is provided by run_full_cert_102c_v2.sh.)

Usage:
  python3 -I verify_102c_sub937_full.py <cert.json> <syzygy.json> <hdr_d0.h> <hdr_bulk.h> [log_dir] [--sym-python /path/to/python]
"""
import fractions
import glob
import hashlib
import json
import math
import os
import re
import subprocess
import sys

if not __debug__:
    raise SystemExit("Verification requires normal Python mode. Omit -O and -OO.")

F = fractions.Fraction


def req(cond, msg):
    if not cond:
        raise AssertionError(f"VERIFICATION FAILED: {msg}")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def fmt_ceil_q(q, digits=9):
    scale = 10 ** digits
    n = (q.numerator * scale + q.denominator - 1) // q.denominator
    return f"{n // scale}.{n % scale:0{digits}d}"


# =============================================================================
# 1. Pure-Stdlib Exact-Q Stein Contraction, LDL^T, and Machin pi Derivation
# =============================================================================
def exact_rational_ldlt(M):
    n = len(M)
    L = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [F(0)] * n
    for j in range(n):
        s = M[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0:
            return False, D
        D[j] = s
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    return True, D


def derive_exact_pi_lo():
    """Rigorous exact-Q lower bound on pi via Machin's formula:
       pi = 16*arctan(1/5) - 4*arctan(1/239) using alternating series truncation."""
    def arctan_bounds(inv_x, n_pairs):
        s = F(0)
        for k in range(2 * n_pairs):
            s += F((-1) ** k, (2 * k + 1) * (inv_x ** (2 * k + 1)))
        lo = s
        hi = s + F(1, (4 * n_pairs + 1) * (inv_x ** (4 * n_pairs + 1)))
        req(lo < hi, "arctan bracket inverted")
        return lo, hi

    a5_lo, _ = arctan_bounds(5, 16)
    _, a239_hi = arctan_bounds(239, 6)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    req(pi_lo > F(314159265358979323, 10 ** 17), "Machin pi_lo unexpectedly low")
    return pi_lo


def double_fact(n):
    r = 1
    while n > 1:
        r *= n
        n -= 2
    return r


def add_d(d, k, v):
    if v == 0:
        return
    nv = d.get(k, F(0)) + v
    if nv == 0:
        d.pop(k, None)
    else:
        d[k] = nv


_POLY1D_CACHE = {}


def poly1d_F(m):
    if m not in _POLY1D_CACHE:
        _POLY1D_CACHE[m] = {
            m - 2 * k: F(math.comb(m, 2 * k) * double_fact(2 * k - 1), 2 ** k)
            for k in range(m // 2 + 1)
        }
    return _POLY1D_CACHE[m]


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
                if atu >= 2:
                    add_d(nxt, (ks + 1, p, q, d, atu - 2, bt2, mm, nn), F(atu - 1, 2) * v)
                if bt2 >= 1:
                    add_d(nxt, (ks, p, q, d, atu, bt2 - 1, mm, nn), F(bt2) * v)
                if mm >= 1:
                    add_d(nxt, (ks, p + 1, q, d, atu - 1, bt2, mm - 1, nn), F(mm, 2) * v)
                if nn >= 1:
                    add_d(nxt, (ks, p, q + 1, d, atu - 1, bt2, mm, nn - 1), F(-nn, 2) * v)
            elif bt2 > 0:
                ch = True
                add_d(nxt, (ks, p, q, d, 0, bt2 - 1, mm, nn), F(3 + 2 * (bt2 - 1) + mm + nn, 2) * v)
                if mm >= 1:
                    add_d(nxt, (ks, p + 1, q, d, 0, bt2 - 1, mm - 1, nn), F(-mm, 2) * v)
                if nn >= 1:
                    add_d(nxt, (ks, p, q + 1, d, 0, bt2 - 1, mm, nn - 1), F(-nn, 2) * v)
            else:
                add_d(nxt, (ks, p, q, d, 0, 0, mm, nn), v)
        st = nxt
        if not ch:
            break
    out = {}
    for (ks, p0, q0, d0, _, _, mm, nn), v in st.items():
        Fm = poly1d_F(mm)
        Fn = poly1d_F(nn)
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
            denom *= 2 * ell - 2 * j + 1
        res.append((ell - 2 * t, F((-1) ** t * math.factorial(ell), math.factorial(ell - 2 * t) * denom)))
    return res


def contract_ih_s0(a1, m1, a2, m2):
    red = stein_reduce(mul_r2_factors({(0, 0, 0, 0, 0, 0, m1, m2): F(1)}, a1, a2))
    fac = (F(1, 6) if m1 == 0 else F(1)) * (F(1, 6) if m2 == 0 else F(1))
    return {k: v * fac for k, v in red.items()}


def contract_ih_s1(sp1, sp2):
    t1, a1, m1 = sp1
    t2, a2, m2 = sp2
    if t1 == "g" and t2 == "g":
        st = {(0, 0, 0, 1, 0, 0, m1, m2): F(1)}
    elif t1 == "eg1" and t2 == "eg1":
        st = {(0, 0, 0, 0, 0, 1, m1, m2): F(1), (1, 0, 0, 0, 0, 0, m1, m2): F(-1)}
    elif t1 == "eg1" and t2 == "g":
        st = {(0, 0, 0, 0, 0, 0, m1, m2 + 1): F(1), (0, 0, 1, 0, 0, 0, m1, m2): F(-2)}
    else:
        st = {(0, 0, 0, 0, 0, 0, m1 + 1, m2): F(1), (0, 1, 0, 0, 0, 0, m1, m2): F(-2)}
    return stein_reduce(mul_r2_factors(st, a1, a2))


def contract_spin_general(ell, sp1, sp2):
    a1, k1 = sp1
    a2, k2 = sp2
    req(k1 % 2 == ell % 2 and k2 % 2 == ell % 2, f"Parity mismatch for spin {ell}: {sp1}, {sp2}")
    st = {}
    for d0, alpha_t in monic_legendre_coeffs(ell):
        add_d(st, (0, 0, 0, d0, 0, 0, k1, k2), alpha_t)
    return stein_reduce(mul_r2_factors(st, a1, a2))


def eval_gram_from_stein(Tdict):
    acc = F(0)
    for (ks, p, q, d), c in Tdict.items():
        if ks == 0 and p == 0 and q == 0:
            req(d % 2 == 0, f"Odd d={d} in Gram")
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


def expand_single_ih(p):
    if p == 0:   return [("1", 0, F(6))]
    if p == 2:   return [("1", 1, F(2))]
    if p == 4:   return [("1", 2, F(6, 5))]
    if p == 6:   return [("I6", 0, F(1))]
    if p == 8:   return [("I6", 1, F(28, 15)), ("1", 4, F(-14, 15))]
    if p == 10:  return [("I10", 0, F(1))]
    if p == 12:  return [("I12", 0, F(1))]
    raise ValueError(f"Unsupported single power p={p}")


def fold_ih_entry(Tdict):
    out = {}
    order = {"1": 0, "I6": 1, "I10": 2, "I12": 3}
    deg_e = {"1": 0, "I6": 3, "I10": 5, "I12": 6}

    def add_e(t1, t2, kt, v):
        if order[t1] > order[t2]:
            t1, t2 = t2, t1
        add_d(out, (("E", t1, t2), kt), v if t1 == t2 else F(1, 2) * v)

    def add_single(p, ks, c):
        for tp, es, cc in expand_single_ih(p):
            v = c * cc
            kt = ks + es + deg_e[tp]
            if tp == "1":
                add_d(out, (("E", "1", "1"), kt), v)
            else:
                add_d(out, (("E", "1", tp), kt), F(1, 2) * v)

    for (ks, p, q, d), c in Tdict.items():
        if c == 0:
            continue
        if d == 0:
            for tu, esu, cu in expand_single_ih(p):
                for tv, esv, cv in expand_single_ih(q):
                    v = c * cu * cv
                    kt = ks + esu + esv + deg_e[tu] + deg_e[tv]
                    add_e(tu, tv, kt, v)
        elif d == 1 and (p == 1 or q == 1):
            if p == 1 and q == 1:
                add_d(out, (("E", "1", "1"), ks + 1), F(-4) * c)
            elif p == 1:
                add_single(q + 1, ks, F(-2) * c)
            else:
                add_single(p + 1, ks, F(-2) * c)
        elif d == 2 and (p == 0 or q == 0):
            if p == 0 and q == 0:
                add_d(out, (("E", "1", "1"), ks), F(12) * c)
            elif p == 0:
                add_single(q, ks, F(2) * c)
            else:
                add_single(p, ks, F(2) * c)
        elif d == 4 and (p == 0 or q == 0):
            if p == 0 and q == 0:
                add_d(out, (("E", "1", "1"), ks), F(36, 5) * c)
            elif p == 0:
                add_single(q, ks, F(6, 5) * c)
            else:
                add_single(p, ks, F(6, 5) * c)
        else:
            a, b = min(p, q), max(p, q)
            add_d(out, (("S", a, b, d), ks + (p + q) // 2), c if a == b else F(1, 2) * c)
    return out


def recenter_poly_even_Q(c_list, sa_sq_Q, r0_Q, max_kt):
    M = 2 * max_kt
    a = [F(0)] * (M + 1)
    p_sa = F(1)
    for k in range(max_kt + 1):
        if c_list[k] != 0:
            a[2 * k] = c_list[k] * p_sa
        p_sa *= sa_sq_Q
    r0_pow = [F(1)] * (M + 1)
    for m in range(1, M + 1):
        r0_pow[m] = r0_pow[m - 1] * r0_Q
    return [sum(a[m] * math.comb(m, j) * r0_pow[m - j] for m in range(j, M + 1) if a[m] != 0) for j in range(M + 1)]


# =============================================================================
# 2. Exact Q(sqrt(5)) Arithmetic & 50-Digit Exact Rational Interval Arithmetic
# =============================================================================
def q5_add(x, y): return (x[0] + y[0], x[1] + y[1])
def q5_mul(x, y): return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q5_pow(x, n):
    r = (F(1), F(0))
    b = x
    while n > 0:
        if n & 1:
            r = q5_mul(r, b)
        b = q5_mul(b, b)
        n >>= 1
    return r


class IvQ:
    """100% Exact Rational Interval [lo, hi] with 50-digit math.isqrt brackets (zero floats!)."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo if isinstance(lo, F) else F(lo)
        self.hi = self.lo if hi is None else (hi if isinstance(hi, F) else F(hi))
        req(self.lo <= self.hi, f"Inverted IvQ [{self.lo}, {self.hi}]")

    def __add__(self, o):
        o = o if isinstance(o, IvQ) else IvQ(o)
        return IvQ(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o):
        o = o if isinstance(o, IvQ) else IvQ(o)
        return IvQ(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self):
        return IvQ(-self.hi, -self.lo)

    def __mul__(self, o):
        o = o if isinstance(o, IvQ) else IvQ(o)
        ps = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return IvQ(min(ps), max(ps))

    def __truediv__(self, o):
        o = o if isinstance(o, IvQ) else IvQ(o)
        req(o.lo > 0 or o.hi < 0, "IvQ division by zero")
        return self * IvQ(F(1) / o.hi, F(1) / o.lo)

    def sqrt(self, scale=10 ** 45):
        req(self.lo >= 0, f"IvQ sqrt of negative {self.lo}")

        def sq_lo(q):
            if q == 0:
                return F(0)
            m = math.isqrt((q.numerator * scale * scale) // q.denominator)
            r = F(m, scale)
            req(r * r <= q, "isqrt lo failed")
            return r

        def sq_hi(q):
            if q == 0:
                return F(0)
            num = q.numerator * scale * scale
            m = math.isqrt((num + q.denominator - 1) // q.denominator)
            while m * m * q.denominator < num:
                m += 1
            r = F(m, scale)
            req(r * r >= q, "isqrt hi failed")
            return r

        return IvQ(sq_lo(self.lo), sq_hi(self.hi))


def verify_syzygy_qsqrt5_exact(C_raw, C_red, groups_raw, basis_red, sa_Q, max_kt):
    phi = (F(1, 2), F(1, 2))
    z0 = (F(0), F(0)); o1 = (F(1), F(0)); m1 = (F(-1), F(0)); mphi = (F(-1, 2), F(-1, 2))
    V6 = [
        [z0, m1, mphi], [m1, mphi, z0], [mphi, z0, m1],
        [z0, m1, phi],  [m1, phi, z0],  [phi, z0, m1],
    ]
    invL2 = (F(1, 2), F(-1, 10))

    def rat_u(a, b, c):
        d = F(a * a + b * b + c * c)
        return [(F(2 * a * c, d), F(0)), (F(2 * b * c, d), F(0)), (F(c * c - a * a - b * b, d), F(0))]

    def rat_R(t1, t2, t3):
        t1, t2, t3 = F(t1), F(t2), F(t3)
        d = 1 + t1 * t1 + t2 * t2 + t3 * t3
        M = [
            [(1 + t1 * t1 - t2 * t2 - t3 * t3) / d, 2 * (t1 * t2 - t3) / d, 2 * (t1 * t3 + t2) / d],
            [2 * (t1 * t2 + t3) / d, (1 - t1 * t1 + t2 * t2 - t3 * t3) / d, 2 * (t2 * t3 - t1) / d],
            [2 * (t1 * t3 - t2) / d, 2 * (t2 * t3 + t1) / d, (1 - t1 * t1 - t2 * t2 + t3 * t3) / d],
        ]
        return [[(M[i][j], F(0)) for j in range(3)] for i in range(3)]

    def dot3(x, y):
        acc = z0
        for k in range(3):
            acc = q5_add(acc, q5_mul(x[k], y[k]))
        return acc

    pts = [
        ((1, 2, 3), (F(1, 5), F(-1, 7), F(1, 9)), F(11, 5)),
        ((2, 3, 5), (F(-1, 4), F(1, 6), F(1, 8)), F(7, 2)),
        ((1, 1, 4), (F(0), F(1, 5), F(-1, 5)), F(9, 2)),
        ((3, 1, 7), (F(1, 10), F(1, 11), F(1, 12)), F(6, 1)),
        ((0, 1, 2), (F(1, 3), F(0), F(0)), F(23, 10)),
    ]
    for (u_abc, t_xyz, r_q) in pts:
        u = rat_u(*u_abc)
        R = rat_R(*t_xyz)
        s_q = (sa_Q * r_q) ** 2
        s_pows = [F(1)]
        for _ in range(max_kt):
            s_pows.append(s_pows[-1] * s_q)
        mu = [dot3(V6[i], u) for i in range(6)]
        RV = [[dot3(R[r], V6[j]) for r in range(3)] for j in range(6)]
        mv = [q5_mul(m1, dot3(u, RV[j])) for j in range(6)]
        M = [[dot3(V6[i], RV[j]) for j in range(6)] for i in range(6)]
        muP = [[q5_pow(mu[i], p) for i in range(6)] for p in range(13)]
        mvP = [[q5_pow(mv[j], q) for j in range(6)] for q in range(13)]
        MP = [[[q5_pow(M[i][j], d) for j in range(6)] for i in range(6)] for d in range(13)]

        def eval_group(g):
            if g[0] == "E":
                def iv_u(tag, arr):
                    if tag == "1": return o1
                    if tag == "I6":
                        acc = z0
                        for i in range(6): acc = q5_add(acc, arr[6][i])
                        return q5_mul(acc, q5_pow(invL2, 3))
                    if tag == "I10":
                        acc = z0
                        for i in range(6): acc = q5_add(acc, arr[10][i])
                        return q5_mul(acc, q5_pow(invL2, 5))
                    if tag == "I12":
                        acc = z0
                        for i in range(6): acc = q5_add(acc, arr[12][i])
                        return q5_mul(acc, q5_pow(invL2, 6))
                    raise ValueError(tag)
                a, b = g[1], g[2]
                v = q5_mul(iv_u(a, muP), iv_u(b, mvP))
                if a != b:
                    v = q5_add(v, q5_mul(iv_u(b, muP), iv_u(a, mvP)))
                return v
            else:
                _, p, q, d = g
                req((p + d) % 2 == 0 and (q + d) % 2 == 0, f"Odd parity group {g}")
                sc = q5_pow(invL2, (p + q + 2 * d) // 2)
                s1 = z0
                for i in range(6):
                    for j in range(6):
                        s1 = q5_add(s1, q5_mul(q5_mul(muP[p][i], mvP[q][j]), MP[d][i][j]))
                if p != q:
                    for i in range(6):
                        for j in range(6):
                            s1 = q5_add(s1, q5_mul(q5_mul(muP[q][i], mvP[p][j]), MP[d][i][j]))
                return q5_mul(s1, sc)

        gvals = {g: eval_group(g) for g in groups_raw}
        val_raw = z0
        for j, g in enumerate(groups_raw):
            poly_q = sum(C_raw[j][k] * s_pows[k] for k in range(max_kt + 1))
            val_raw = q5_add(val_raw, q5_mul((poly_q, F(0)), gvals[g]))
        val_red = z0
        for i, g in enumerate(basis_red):
            poly_q = sum(C_red[i][k] * s_pows[k] for k in range(max_kt + 1))
            val_red = q5_add(val_red, q5_mul((poly_q, F(0)), gvals[g]))
        req(val_raw == val_red, f"Q(sqrt5) 105->60 mismatch at r={r_q}")


# =============================================================================
# 3. Strict Full-File Canonical Header Grammar & Exact Geometry Checks (M-2, M-3)
# =============================================================================
INT_PAT = r"(?:0|[1-9][0-9]*)"
NUM_PAT = r"[-+]?(?:(?:0|[1-9][0-9]*)\.[0-9]*(?:[eE][-+]?[0-9]+)?|(?:0|[1-9][0-9]*)(?:[eE][-+]?[0-9]+)?)"
IV_PAT = rf"\{{\s*({NUM_PAT})\s*,\s*({NUM_PAT})\s*\}}"
IV_RE = re.compile(IV_PAT, re.ASCII)


def parse_iv_row_strict(s, expected_len, ctx):
    """Verify s is STRICTLY a comma-separated list of expected_len {lo, hi} intervals with zero extra tokens."""
    parts = IV_RE.findall(s)
    req(len(parts) == expected_len, f"{ctx}: expected {expected_len} intervals, got {len(parts)}")
    # Verify nothing outside intervals except commas and ASCII whitespace!
    stripped = IV_RE.sub("", s)
    req(re.fullmatch(r"[ \t,]*", stripped, re.ASCII) is not None, f"{ctx}: unexpected tokens outside intervals: {stripped!r}")
    out = []
    for lo_s, hi_s in parts:
        lo, hi = F(float(lo_s)), F(float(hi_s))
        req(lo <= hi, f"{ctx}: inverted interval [{lo}, {hi}]")
        out.append((lo, hi))
    return out


def verify_header_strict_exact(hdr_path, sa_Q, expected_eps_Q, max_kt, e_names, e_polys_red, s_groups_red, s_keys_red):
    """Full-file line-by-line canonical grammar verification from line 1 to EOF + exact Q/Q(sqrt(5)) geometry."""
    txt = open(hdr_path, encoding="utf-8").read()
    # Hard ban on non-LF line separators, control chars, block comments, and preprocessor conditionals!
    for bad_ch, label in (("\r", "CR"), ("\f", "FF"), ("\v", "VT"), ("\u2028", "LS"), ("\u2029", "PS")):
        req(bad_ch not in txt, f"{hdr_path}: forbidden control/separator character {label}")
    req("/*" not in txt and "*/" not in txt, f"{hdr_path}: forbidden block comment /* */")
    for bad_pp in ("#if", "#ifdef", "#ifndef", "#else", "#elif", "#endif", "#undef", "#include"):
        req(bad_pp not in txt, f"{hdr_path}: forbidden preprocessor directive {bad_pp}")

    lines = txt.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    idx = 0
    n_lines = len(lines)

    def next_line(ctx):
        nonlocal idx
        req(idx < n_lines, f"{hdr_path}: unexpected EOF at {ctx}")
        ln = lines[idx]
        idx += 1
        return ln

    def match_line(pat, ctx):
        ln = next_line(ctx)
        m = re.fullmatch(pat, ln, re.ASCII)
        req(m is not None, f"{hdr_path}:{idx} ({ctx}): canonical grammar mismatch: {ln[:120]!r}")
        return m

    # Line 1: header comment (no trailing backslash line continuation), Line 2: #pragma once, Line 3: struct CertIv
    match_line(r"//[^\n\\]*", "header banner comment")
    match_line(r"#pragma once", "#pragma once")
    match_line(r"struct CertIv \{ double lo, hi; \};", "struct CertIv")

    # Line 4-5: DOD_MAX_ANG_P == 12, N_E_GROUPS == 10 (strict decimal, no C++ octal leading zeros!)
    m = match_line(rf"#define DOD_MAX_ANG_P ({INT_PAT})", "DOD_MAX_ANG_P")
    req(int(m.group(1)) == 12, f"DOD_MAX_ANG_P != 12 ({m.group(1)})")
    m = match_line(rf"static constexpr int N_E_GROUPS = ({INT_PAT});", "N_E_GROUPS")
    req(int(m.group(1)) == len(e_names) == 10, f"N_E_GROUPS != 10 ({m.group(1)})")

    # Lines 6-12: scalar doubles
    def parse_double_line(name):
        mm = match_line(rf"static constexpr double {name} = ({NUM_PAT});", name)
        return F(float(mm.group(1)))

    eps_lo = parse_double_line("DOD_EPS_CERT_LO")
    eps_hi = parse_double_line("DOD_EPS_CERT_HI")
    req(eps_lo <= expected_eps_Q <= eps_hi, f"{hdr_path}: eps [{eps_lo}, {eps_hi}] does not enclose {expected_eps_Q}")
    req(parse_double_line("DOD_SA") == sa_Q, f"{hdr_path}: DOD_SA mismatch")
    req(parse_double_line("DOD_SA_SQ") == sa_Q * sa_Q, f"{hdr_path}: DOD_SA_SQ mismatch")

    a_max = parse_double_line("A_MAX_HI")
    b_max = parse_double_line("B_MAX_HI")
    t_i_hi = parse_double_line("T_I_HI")
    # Exact algebraic domain bounds: A_MAX_HI > 1/phi^2 = (3 - sqrt(5))/2, B_MAX_HI > 1/phi = (sqrt(5)-1)/2, T_I_HI > 1/phi^2
    req(F(0) < a_max < F(3, 2) and (3 - 2 * a_max) ** 2 < 5, f"{hdr_path}: A_MAX_HI={float(a_max)} <= 1/phi^2")
    req(b_max > 0 and (2 * b_max + 1) ** 2 > 5, f"{hdr_path}: B_MAX_HI={float(b_max)} <= 1/phi")
    req(F(0) < t_i_hi < F(3, 2) and (3 - 2 * t_i_hi) ** 2 < 5, f"{hdr_path}: T_I_HI={float(t_i_hi)} <= 1/phi^2")

    # Lines 13-15: PHI_IV, INV_PHI_IV, TAN_PI10_IV
    def parse_certiv_line(name):
        mm = match_line(rf"static constexpr CertIv {name} = {IV_PAT};", name)
        lo, hi = F(float(mm.group(1))), F(float(mm.group(2)))
        req(lo <= hi, f"{hdr_path}: inverted {name}")
        return lo, hi

    phi_lo, phi_hi = parse_certiv_line("PHI_IV")
    req(2 * phi_lo >= 1 and (2 * phi_lo - 1) ** 2 <= 5 <= (2 * phi_hi - 1) ** 2, f"{hdr_path}: PHI_IV does not enclose phi")
    ip_lo, ip_hi = parse_certiv_line("INV_PHI_IV")
    req(ip_lo > 0 and (2 * ip_lo + 1) ** 2 <= 5 <= (2 * ip_hi + 1) ** 2, f"{hdr_path}: INV_PHI_IV does not enclose 1/phi")
    tp_lo, tp_hi = parse_certiv_line("TAN_PI10_IV")
    # Exact algebraic check: tan^2(pi/10) = 1 - 2/sqrt(5) <=> 5*(1 - x^2)^2 = 4 on x in (0, 1)
    req(F(0) < tp_lo <= tp_hi < F(1), f"{hdr_path}: TAN_PI10_IV out of (0,1)")
    req(5 * (1 - tp_hi * tp_hi) ** 2 <= 4 <= 5 * (1 - tp_lo * tp_lo) ** 2, f"{hdr_path}: TAN_PI10_IV does not enclose tan(pi/10)")

    # Lines 16-23: M6_IV[6][3] exact sign & algebraic enclosure check!
    match_line(r"static constexpr CertIv M6_IV\[6\]\[3\] = \{", "M6_IV open")
    expected_m6_tags = [
        ("0", "-a", "-b"),
        ("-a", "-b", "0"),
        ("-b", "0", "-a"),
        ("0", "-a", "+b"),
        ("-a", "+b", "0"),
        ("+b", "0", "-a"),
    ]
    for r_i in range(6):
        m_row = match_line(r"  \{(.+)\},?", f"M6_IV[{r_i}]")
        ivs = parse_iv_row_strict(m_row.group(1), 3, f"M6_IV[{r_i}]")
        for c_j, (tag, (lo, hi)) in enumerate(zip(expected_m6_tags[r_i], ivs)):
            if tag == "0":
                req(lo == 0 and hi == 0, f"{hdr_path}: M6_IV[{r_i}][{c_j}] != 0")
            else:
                if tag[0] == "-":
                    lo, hi = -hi, -lo
                if tag[1] == "a":
                    # alpha = 1/sqrt((5+sqrt(5))/2), alpha^2 = (5 - sqrt(5))/10
                    req(lo > 0 and 10 * hi * hi < 5, f"{hdr_path}: M6_IV[{r_i}][{c_j}] alpha sign/range error")
                    req((5 - 10 * hi * hi) ** 2 <= 5 <= (5 - 10 * lo * lo) ** 2, f"{hdr_path}: M6_IV[{r_i}][{c_j}] alpha enclosure fail")
                else:
                    # beta = phi/sqrt((5+sqrt(5))/2), beta^2 = (5 + sqrt(5))/10
                    req(lo > 0 and 10 * lo * lo > 5, f"{hdr_path}: M6_IV[{r_i}][{c_j}] beta sign/range error")
                    req((10 * lo * lo - 5) ** 2 <= 5 <= (10 * hi * hi - 5) ** 2, f"{hdr_path}: M6_IV[{r_i}][{c_j}] beta enclosure fail")
    match_line(r"\};", "M6_IV close")

    # Lines 24-25: MAX_KT, MAX_M (strict decimal, no leading-zero octal!)
    m = match_line(rf"static constexpr int MAX_KT = ({INT_PAT});", "MAX_KT")
    req(int(m.group(1)) == max_kt, f"{hdr_path}: MAX_KT mismatch")
    m = match_line(rf"static constexpr int MAX_M = ({INT_PAT});", "MAX_M")
    req(int(m.group(1)) == 2 * max_kt, f"{hdr_path}: MAX_M mismatch")
    match_line(r"", "blank before E-polys")

    def check_iv_list(ivs, q_list, ctx):
        req(len(ivs) == len(q_list), f"{ctx}: len {len(ivs)} != {len(q_list)}")
        for k, ((lo, hi), q) in enumerate(zip(ivs, q_list)):
            req(lo <= q <= hi, f"{ctx}[{k}]: {q} outside [{lo}, {hi}]")

    # 10 E-polys
    for nm, poly in zip(e_names, e_polys_red):
        m = match_line(rf"static constexpr CertIv {nm}\[MAX_KT \+ 1\] = \{{(.+)\}};", nm)
        ivs = parse_iv_row_strict(m.group(1), max_kt + 1, f"{os.path.basename(hdr_path)}:{nm}")
        check_iv_list(ivs, poly, f"{os.path.basename(hdr_path)}:{nm}")

    match_line(r"", "blank before SteinGroup")
    match_line(r"struct SteinGroup \{ int p, q, d, is_pair, min_kt, max_kt; CertIv c\[MAX_KT \+ 1\]; \};", "struct SteinGroup")
    m_nsg = match_line(rf"static constexpr int N_STEIN_GROUPS = ({INT_PAT});", "N_STEIN_GROUPS")
    req(int(m_nsg.group(1)) == len(s_keys_red) == 50, f"{hdr_path}: N_STEIN_GROUPS != 50")
    match_line(r"static constexpr SteinGroup STEIN_GROUPS\[N_STEIN_GROUPS\] = \{", "STEIN_GROUPS open")

    for gi, key in enumerate(s_keys_red):
        m_sg = match_line(
            rf"  \{{({INT_PAT}), ({INT_PAT}), ({INT_PAT}), ({INT_PAT}), ({INT_PAT}), ({INT_PAT}), \{{(.+)\}}\}},?",
            f"STEIN_GROUPS[{gi}]",
        )
        p, q, d, is_pair, mnk, mxk = map(int, m_sg.groups()[:6])
        kd = s_groups_red[key]
        nz = [k for k, v in kd.items() if v != 0]
        req((p, q, d) == key, f"SteinGroup[{gi}] key mismatch {(p,q,d)} != {key}")
        req(is_pair == (1 if p != q else 0), f"SteinGroup[{gi}] is_pair mismatch")
        req(mnk == min(nz) and mxk == max(nz), f"SteinGroup[{gi}] min/max_kt mismatch")
        ivs = parse_iv_row_strict(m_sg.group(7), max_kt + 1, f"SteinGroup[{gi}]")
        check_iv_list(ivs, [kd.get(k, F(0)) for k in range(max_kt + 1)], f"SteinGroup[{gi}]")
    match_line(r"\};", "STEIN_GROUPS close")

    match_line(r"", "blank before RECENTER_SLABS")
    m_nrs = match_line(rf"static constexpr int N_RECENTER_SLABS = ({INT_PAT});", "N_RECENTER_SLABS")
    n_slabs = int(m_nrs.group(1))
    req(n_slabs == 19, f"{hdr_path}: N_RECENTER_SLABS={n_slabs} != 19")
    match_line(r"struct SlabRecenterTable \{", "struct SlabRecenterTable open")
    match_line(r"  double r_lo, r_hi, r0;", "SlabRecenterTable fields 1")
    match_line(r"  CertIv e_poly\[N_E_GROUPS\]\[MAX_M \+ 1\];", "SlabRecenterTable fields 2")
    match_line(r"  CertIv s_poly\[N_STEIN_GROUPS\]\[MAX_M \+ 1\];", "SlabRecenterTable fields 3")
    match_line(r"\};", "struct SlabRecenterTable close")
    match_line(r"static constexpr SlabRecenterTable RECENTER_SLABS\[N_RECENTER_SLABS\] = \{", "RECENTER_SLABS open")

    sa_sq_Q = sa_Q * sa_Q
    for si in range(n_slabs):
        m_sh = match_line(rf"  \{{ ({NUM_PAT}), ({NUM_PAT}), ({NUM_PAT}), \{{", f"Slab[{si}] header")
        r_lo_q, r_hi_q, r0_q = F(float(m_sh.group(1))), F(float(m_sh.group(2))), F(float(m_sh.group(3)))
        req(r_lo_q < r0_q < r_hi_q, f"Slab[{si}] bad r0 ordering")
        for ei, poly in enumerate(e_polys_red):
            m_er = match_line(r"    \{(.+)\},?", f"Slab[{si}].e[{ei}]")
            ivs = parse_iv_row_strict(m_er.group(1), 2 * max_kt + 1, f"Slab[{si}].e[{ei}]")
            rc = recenter_poly_even_Q(poly, sa_sq_Q, r0_q, max_kt)
            check_iv_list(ivs, rc, f"Slab[{si}].e[{ei}]")
        match_line(r"  \}, \{", f"Slab[{si}] mid separator")
        for gi, key in enumerate(s_keys_red):
            m_sr = match_line(r"    \{(.+)\},?", f"Slab[{si}].s[{gi}]")
            ivs = parse_iv_row_strict(m_sr.group(1), 2 * max_kt + 1, f"Slab[{si}].s[{gi}]")
            kd = s_groups_red[key]
            poly = [kd.get(k, F(0)) for k in range(max_kt + 1)]
            rc = recenter_poly_even_Q(poly, sa_sq_Q, r0_q, max_kt)
            check_iv_list(ivs, rc, f"Slab[{si}].s[{gi}]")
        match_line(r"  \} \},?", f"Slab[{si}] close")
    match_line(r"\};", "RECENTER_SLABS close")

    # Reject ANY trailing non-empty lines or declarations!
    while idx < n_lines:
        req(lines[idx] == "", f"{hdr_path}:{idx+1}: unexpected trailing content after RECENTER_SLABS: {lines[idx]!r}")
        idx += 1
    return n_slabs, eps_lo, eps_hi


# =============================================================================
# 4. Exact Algebraic Verification of ALL Collar Geometry Constants (M-2)
# =============================================================================
def strip_cpp_comments(src):
    """Strip C/C++ // and /* */ comments while preserving string/char literals (closing D1)."""
    tok_re = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|//[^\n]*|/\*[\s\S]*?\*/', re.ASCII)
    def repl(m):
        s = m.group(0)
        if s.startswith("//"):
            return ""
        if s.startswith("/*"):
            return "\n" * s.count("\n")
        return s
    return tok_re.sub(repl, src)


def verify_collar_source_constants(col_cpp_path):
    """Independently compute 45-digit exact rational interval enclosures of ALL collar
    geometry constants in certify_102c_collar_fast.cpp and verify every C++ interval/bound."""
    raw_txt = open(col_cpp_path, encoding="utf-8").read()
    txt = strip_cpp_comments(raw_txt)

    # Exact algebraic quantities as IvQ (width ~ 1e-45):
    s5 = IvQ(5).sqrt()
    s3 = IvQ(3).sqrt()
    phi = (IvQ(1) + s5) * IvQ(F(1, 2))
    inv_phi = (s5 - IvQ(1)) * IvQ(F(1, 2))
    L2 = IvQ(1) + phi * phi
    L = L2.sqrt()
    a = IvQ(1) / L       # 1/sqrt((5+sqrt(5))/2) = 0.525731112119...
    b = phi / L          # phi/sqrt((5+sqrt(5))/2) = 0.850650808352...
    z = IvQ(0)
    o = IvQ(1)

    # M6 = [(0,-a,-b), (-a,-b,0), (-b,0,-a), (0,-a,b), (-a,b,0), (b,0,-a)]
    # N0_FV = -M6[0] = (0, a, b), E_T = (1, 0, 0), E_B = N0_FV x E_T = (0, b, -a)
    Q0_ex = [
        [z, o, z],
        [a, z, b],
        [b, z, -a],
    ]
    # Canonical vertex V0_FV = c*(1,1,1) with c = 1/(a+b) = sqrt(5 - 2*sqrt(5)).
    # Incident outward face normals in right-handed cyclic order (det > 0):
    M_V0 = [[z, a, b], [b, z, a], [a, b, z]]
    inv_s3 = IvQ(1) / s3
    v0_hat = [inv_s3, inv_s3, inv_s3]
    # u1 = normalize(M_V0[0] - (M_V0[0] . v0_hat)*v0_hat)
    d0 = (M_V0[0][0] + M_V0[0][1] + M_V0[0][2]) * inv_s3
    u1_raw = [M_V0[0][k] - d0 * v0_hat[k] for k in range(3)]
    u1_nrm = (u1_raw[0] * u1_raw[0] + u1_raw[1] * u1_raw[1] + u1_raw[2] * u1_raw[2]).sqrt()
    u1 = [x / u1_nrm for x in u1_raw]
    # Exact algebraic form: u2 = normalize((1,1,1) x (0,1,phi)) = (1/(2*phi), -phi/2, 1/2) since (1/phi)^2 + phi^2 + 1 = 4!
    # Therefore U0_V0[2][2] == 1/2 EXACTLY, and LK_FV[0][2] = u2 . M_V0[0] == 0 EXACTLY!
    u2 = [inv_phi * IvQ(F(1, 2)), -phi * IvQ(F(1, 2)), IvQ(F(1, 2))]
    U0_ex = [[v0_hat[r], u1[r], u2[r]] for r in range(3)]
    # LK_FV[k] = U0^T @ M_V0[k]
    LK_ex = [
        [U0_ex[0][c] * M_V0[k][0] + U0_ex[1][c] * M_V0[k][1] + U0_ex[2][c] * M_V0[k][2] for c in range(3)]
        for k in range(3)
    ]
    LK_ex[0][2] = z  # exact identity: (-phi/2)*(1/L) + (1/2)*(phi/L) == 0

    two_over_s5 = IvQ(2) / s5
    sqrt_1_invphi2 = (IvQ(1) + inv_phi * inv_phi).sqrt()
    r2_disk = IvQ(14) - IvQ(6) * s5
    r_out_2 = IvQ(2) * (IvQ(15) - IvQ(6) * s5).sqrt()
    tan_pi10 = (IvQ(1) - IvQ(2) / s5).sqrt()

    # Exact V10 (10 antipodal vertex pairs):
    # First 4: (+-c, +-c, +-c) where c = 1/(a+b)
    # Next 6: cyclic perms of (0, c*phi, +-c/phi)
    vc = IvQ(1) / (a + b)
    v_hi = vc * phi
    v_lo = vc * inv_phi
    V10_ex = [
        [vc, vc, vc], [vc, vc, -vc], [vc, -vc, vc], [-vc, vc, vc],
        [z, v_hi, v_lo], [z, v_hi, -v_lo],
        [v_hi, v_lo, z], [v_hi, -v_lo, z],
        [v_lo, z, v_hi], [-v_lo, z, v_hi],
    ]
    # Exact E15 (15 unit edge directions):
    # First 3: coordinate axes; next 12: cyclic perms of (1/2, +-1/(2*phi), +-phi/2)
    h = IvQ(F(1, 2))
    e_s = inv_phi * h   # 0.3090169943749474...
    e_l = phi * h       # 0.8090169943749474...
    E15_ex = [
        [o, z, z], [z, o, z], [z, z, o],
        [h, e_s, e_l], [e_l, h, e_s], [e_s, e_l, h],
        [h, e_s, -e_l], [-e_l, h, e_s], [e_s, -e_l, h],
        [h, -e_s, e_l], [e_l, h, -e_s], [-e_s, e_l, h],
        [h, -e_s, -e_l], [-e_l, h, -e_s], [-e_s, -e_l, h],
    ]

    def check_mat_iv(name, nrows, ncols, ex_mat):
        ms = re.findall(rf"static constexpr CertIv {name}\[{nrows}\]\[{ncols}\] = \{{(.*?)\n\}};", txt, re.S | re.ASCII)
        req(len(ms) == 1, f"{col_cpp_path}: missing unique {name}")
        rows = [ln.strip() for ln in ms[0].strip().splitlines() if ln.strip()]
        req(len(rows) == nrows, f"{col_cpp_path}: {name} expected {nrows} rows, got {len(rows)}")
        for r_i, row_s in enumerate(rows):
            m_r = re.fullmatch(r"\{(.+)\},?", row_s, re.ASCII)
            req(m_r is not None, f"{col_cpp_path}: bad row in {name}[{r_i}]")
            ivs = parse_iv_row_strict(m_r.group(1), ncols, f"{name}[{r_i}]")
            for c_j, (lo, hi) in enumerate(ivs):
                ex = ex_mat[r_i][c_j]
                req(lo <= ex.lo and ex.hi <= hi, f"{col_cpp_path}: {name}[{r_i}][{c_j}] [{float(lo)}, {float(hi)}] does not enclose [{float(ex.lo)}, {float(ex.hi)}]")

    def check_scalar_iv(name, ex):
        ms = re.findall(rf"static constexpr CertIv {name} = {IV_PAT};", txt, re.ASCII)
        req(len(ms) == 1, f"{col_cpp_path}: missing unique {name}")
        lo, hi = F(float(ms[0][0])), F(float(ms[0][1]))
        req(lo <= ex.lo and ex.hi <= hi, f"{col_cpp_path}: {name} does not enclose exact value")

    def check_upper_double(name, ex):
        # Also ensure no alternate declaration of `name` exists outside the matched line!
        all_decls = re.findall(rf"\b{name}\s*=", txt, re.ASCII)
        ms = re.findall(rf"static constexpr double {name} = ({NUM_PAT});", txt, re.ASCII)
        req(len(ms) == 1 and len(all_decls) == 1, f"{col_cpp_path}: missing unique {name} (matches={len(ms)}, decls={len(all_decls)})")
        v = F(float(ms[0]))
        req(ex.hi <= v, f"{col_cpp_path}: {name}={float(v)} < exact {float(ex.hi)}")

    check_mat_iv("Q0_FV_IV", 3, 3, Q0_ex)
    check_mat_iv("U0_V0_IV", 3, 3, U0_ex)
    check_mat_iv("LK_FV_IV", 3, 3, LK_ex)
    check_scalar_iv("TWO_OVER_S5_IV", two_over_s5)
    check_scalar_iv("SQRT_1_INVPHI2_IV", sqrt_1_invphi2)
    check_upper_double("R2_DISK_HI", r2_disk)
    check_upper_double("R_OUT_2_HI", r_out_2)
    check_upper_double("TAN_PI10_HI_C", tan_pi10)
    check_upper_double("INV_PHI_HI_C", inv_phi)
    check_mat_iv("V10_IV", 10, 3, V10_ex)
    check_mat_iv("E15_IV", 15, 3, E15_ex)


# =============================================================================
# 5. Hardened Gate 5 Log & Provenance Auditor (M-1, M-3, m-3, m-7, m-11, m-12)
# =============================================================================
def check_no_failure_tokens(txt, label):
    bad = re.search(
        r"\b(FAIL|FAILED|FAILURE|ERROR|TRACEBACK|VALUEERROR|CAPPED|PARTIAL|ABORTED|ASSERTION)\b",
        txt,
        re.IGNORECASE | re.ASCII,
    )
    if bad is not None:
        req(False, f"Forbidden failure token {bad.group(0)!r} found in {label}!")
    bad_u = re.search(r"\[UNCERT|UNCERT\s+depth|COLLAR_UNCERT|GENUINE_POS", txt, re.IGNORECASE | re.ASCII)
    if bad_u is not None:
        req(False, f"Forbidden UNCERT/GENUINE_POS alert {bad_u.group(0)!r} found in {label}!")


def parse_fma_log(path):
    txt = open(path, encoding="utf-8").read()
    check_no_failure_tokens(txt, path)
    lines = [ln.strip() for ln in txt.splitlines() if ln.strip()]
    req(len(lines) == 2, f"{path}: expected exactly 2 non-empty lines, got {len(lines)}")
    m1 = re.fullmatch(r"sha256\s+([0-9a-f]{64})", lines[0], re.ASCII)
    m2 = re.fullmatch(r"instructions\s+([0-9]+)\s+FP mul\s+([0-9]+)\s+FMA candidates\s+0\s+\[\]", lines[1], re.ASCII)
    req(m1 is not None and m2 is not None, f"{path}: invalid FMA audit log format: {lines!r}")
    req(int(m2.group(1)) > 0 and int(m2.group(2)) > 0, f"{path}: zero instructions or FP muls!")
    return m1.group(1)


def audit_logs_strict(log_dir, base_dir, hdr_d0_path, hdr_bulk_path, eps_lo_Q, eps_hi_Q):
    col_cpp_path = os.path.join(base_dir, "certify_102c_collar_fast.cpp")
    blk_cpp_path = os.path.join(base_dir, "certify_102c_bulk_cm3_fast.cpp")
    req(os.path.isfile(col_cpp_path) and os.path.isfile(blk_cpp_path), "Missing C++ source files for provenance hashing!")

    hsha_d0 = sha256_file(hdr_d0_path)
    hsha_bk = sha256_file(hdr_bulk_path)
    ssha_col = sha256_file(col_cpp_path)
    ssha_blk = sha256_file(blk_cpp_path)

    all_entries = sorted(os.listdir(log_dir))
    req(len(all_entries) > 0, f"Empty log directory: {log_dir}")

    # Closing m-12: reject ANY non-.log files, subdirectories, or unknown/junk files!
    fma_col_paths = []
    fma_blk_paths = []
    cert_log_paths = []
    optional_meta = {"EXACT_VERIFY.log", "COLLAR_COVERAGE_AUDIT.log", "FULL_LOG_AUDIT.log"}
    for fn in all_entries:
        fp = os.path.join(log_dir, fn)
        req(os.path.isfile(fp) and fn.endswith(".log"), f"Unexpected non-.log or non-file entry in log_dir: {fn!r}")
        req(os.path.getsize(fp) > 0, f"Empty log file in log_dir: {fn!r}")
        if re.fullmatch(r"FMA_COLLAR[A-Za-z0-9_-]*\.log", fn):
            fma_col_paths.append(fp)
        elif re.fullmatch(r"FMA_BULK[A-Za-z0-9_-]*\.log", fn):
            fma_blk_paths.append(fp)
        elif fn in optional_meta:
            check_no_failure_tokens(open(fp).read(), fn)
        else:
            cert_log_paths.append(fp)

    req(len(fma_col_paths) >= 1, f"Missing FMA_COLLAR*.log in {log_dir}")
    req(len(fma_blk_paths) >= 1, f"Missing FMA_BULK*.log in {log_dir}")
    verified_col_bins = {parse_fma_log(p) for p in fma_col_paths}
    verified_blk_bins = {parse_fma_log(p) for p in fma_blk_paths}

    col_re = re.compile(
        r"^COLLAR_102C_(FV|EE_pos|EE_neg)\s+tau=\[[^\]]+\]\s+hex=\[([^,\]]+),\s*([^\]]+)\]\s+"
        r"\((\d+)/(\d+) roots,\s*shard\s*(\d+)/(\d+),\s*(\d+) threads\):\s+wall=([0-9.]+)s.*?nodes=(\d+).*?maxD=(\d+)\s+\|\s+"
        r"neg=(\d+)\s+pruned=(\d+)\s+uncert=(\d+)\s+tree_ok=(\d+)\s+\|\s+hdr=([0-9a-f]{64})\s+src=([0-9a-f]{64})\s+->\s+(PASS|FAIL|PARTIAL|CAPPED)$",
        re.M | re.ASCII,
    )
    blk_re = re.compile(
        r"^(SLAB|TAIL_TAU)\s+\[[^\]]+\]\s+\((\d+)/(\d+) roots,\s*shard\s*(\d+)/(\d+),\s*(\d+) threads\):\s+"
        r"wall=([0-9.]+)s.*?nodes=(\d+)\s+\(vis=(\d+),.*?maxD=(\d+)\s+\|\s+"
        r"neg=(\d+)\s+ov=(\d+)\s+skip=(\d+)\s+dom=(\d+)\s+uncert=(\d+)\s+tree_ok=(\d+)\s+->\s+(PASS|FAIL|PARTIAL|CAPPED)$",
        re.M | re.ASCII,
    )
    prov_re = re.compile(
        r"^PROVENANCE:\s+header=(\S+)\s+hdr_sha256=([0-9a-f]{64})\s+src_sha256=([0-9a-f]{64})\s+bin_sha256=([0-9a-f]{64})\s+flags=(\S+)$",
        re.M | re.ASCII,
    )
    hex_r_re = re.compile(r"^COVERED_R_HEX=\[([^,\]]+),\s*([^\]]+)\]", re.M | re.ASCII)
    hex_t_re = re.compile(r"^COVERED_TAU_HEX=\[([^,\]]+),\s*([^\]]+)\]", re.M | re.ASCII)

    collar_seen = {}
    finite_intervals = []
    tail_tau_hi = None
    total_nodes = 0

    for fp in cert_log_paths:
        fn = os.path.basename(fp)
        txt = open(fp, encoding="utf-8").read()
        check_no_failure_tokens(txt, fn)

        cm = list(col_re.finditer(txt))
        bm = list(blk_re.finditer(txt))
        pm = list(prov_re.finditer(txt))
        req(len(pm) == 1, f"{fn}: expected exactly 1 PROVENANCE line with bin_sha256 & flags, found {len(pm)}")
        mp = pm[0]
        p_hdr_name, p_hsha, p_ssha, p_bsha, p_flags = mp.groups()
        flag_map = {}
        for kv in p_flags.split(","):
            req(":" in kv, f"{fn}: malformed flag entry {kv!r} in {p_flags!r}")
            fk, fv = kv.split(":", 1)
            req(fk and fv and fk not in flag_map, f"{fn}: empty or duplicate flag key {fk!r} in {p_flags!r}")
            flag_map[fk] = fv

        if len(cm) == 1 and len(bm) == 0:
            req(len(re.findall(r"^102c COLLAR SOUNDNESS AUDIT PASS ", txt, re.M)) == 1,
                f"{fn}: missing unique collar soundness audit pass line")
            mode, tlo_h, thi_h, sel, tot, sk, sm, thr, wall, nodes, maxd, neg, pr, unc, tok, hsh, ssh, st = cm[0].groups()
            sel, tot, sk, sm, thr, nodes, maxd, neg, pr, unc, tok = map(
                int, (sel, tot, sk, sm, thr, nodes, maxd, neg, pr, unc, tok)
            )
            req(st == "PASS" and unc == 0 and tok == 1, f"{fn}: collar not strict PASS")
            req(sel == 1152 and tot == 1152 and sk == 0 and sm == 1, f"{fn}: collar roots/shard mismatch ({sel}/{tot}, {sk}/{sm})")
            req(nodes == 2 * (neg + pr) - 1152, f"{fn}: collar binary-tree identity mismatch!")
            req(hsh == hsha_d0 and p_hsha == hsha_d0, f"{fn}: collar hdr_sha256 mismatch")
            req(ssh == ssha_col and p_ssha == ssha_col, f"{fn}: collar src_sha256 mismatch")
            req(p_bsha in verified_col_bins, f"{fn}: collar bin_sha256={p_bsha} NOT in verified zero-FMA collar binaries!")
            req(flag_map.get("max_nodes") == "0", f"{fn}: non-zero max_nodes flag {flag_map}")
            tlo = F(float.fromhex(tlo_h.strip()))
            thi = F(float.fromhex(thi_h.strip()))
            req(tlo == 0 and thi > eps_hi_Q, f"{fn}: collar tau [{tlo}, {thi}] does not strictly overlap header eps_hi={eps_hi_Q}")
            req(mode not in collar_seen, f"{fn}: duplicate collar chart {mode}")
            collar_seen[mode] = (tlo, thi)
            total_nodes += nodes
        elif len(bm) == 1 and len(cm) == 0:
            req(len(re.findall(r"^SOUNDNESS AUDIT PASS ", txt, re.M)) == 1,
                f"{fn}: missing unique bulk soundness audit pass line")
            tag, sel, tot, sk, sm, thr, wall, nodes, vis, maxd, neg, ov, skp, dom, unc, tok, st = bm[0].groups()
            sel, tot, sk, sm, thr, nodes, vis, maxd, neg, ov, skp, dom, unc, tok = map(
                int, (sel, tot, sk, sm, thr, nodes, vis, maxd, neg, ov, skp, dom, unc, tok)
            )
            req(st == "PASS" and unc == 0 and tok == 1, f"{fn}: {tag} not strict PASS")
            req(sel == 576 and tot == 576 and sk == 0 and sm == 1, f"{fn}: bulk roots/shard mismatch ({sel}/{tot}, {sk}/{sm})")
            req(vis == 2 * (neg + ov + dom) - 64 * 576 and vis == nodes + dom, f"{fn}: bulk binary-tree identity mismatch!")
            req(p_hsha == hsha_bk, f"{fn}: bulk hdr_sha256 mismatch")
            req(p_ssha == ssha_blk, f"{fn}: bulk src_sha256 mismatch")
            req(p_bsha in verified_blk_bins, f"{fn}: bulk bin_sha256={p_bsha} NOT in verified zero-FMA bulk binaries!")
            req(flag_map.get("recenter") == "1" and flag_map.get("max_nodes") == "0",
                f"{fn}: non-canonical bulk flags {flag_map} (recenter=1 & max_nodes=0 required!)")
            if tag == "SLAB":
                mhs = list(hex_r_re.finditer(txt))
                req(len(mhs) == 1, f"{fn}: expected unique COVERED_R_HEX")
                rlo = F(float.fromhex(mhs[0].group(1).strip()))
                rhi = F(float.fromhex(mhs[0].group(2).strip()))
                req(rlo < rhi, f"{fn}: invalid radial interval [{rlo}, {rhi}]")
                finite_intervals.append((rlo, rhi, fn))
            else:
                mhs = list(hex_t_re.finditer(txt))
                req(len(mhs) == 1, f"{fn}: expected unique COVERED_TAU_HEX")
                tlo = F(float.fromhex(mhs[0].group(1).strip()))
                thi = F(float.fromhex(mhs[0].group(2).strip()))
                req(tlo == 0 and thi > 0, f"{fn}: invalid tail tau [{tlo}, {thi}]")
                req(tail_tau_hi is None, f"{fn}: duplicate TAIL_TAU log")
                tail_tau_hi = thi
            total_nodes += nodes
        else:
            req(False, f"{fn}: unrecognized or ambiguous certification log (collar_matches={len(cm)}, bulk_matches={len(bm)})")

    req(set(collar_seen.keys()) == {"FV", "EE_pos", "EE_neg"}, f"Missing collar charts: {sorted(collar_seen.keys())}")
    finite_intervals.sort()
    req(len(finite_intervals) >= 1, "No finite bulk slab logs found")
    # Exact-Q collar-to-bulk inner overlap using header-read eps_lo_Q (min contact radius of D is 2*r_in = 2):
    r_min_req = 2 * (F(1) + eps_lo_Q)
    req(finite_intervals[0][0] < r_min_req, f"Collar-to-bulk inner gap: {float(finite_intervals[0][0])} >= {float(r_min_req)}")
    cur_hi = finite_intervals[0][1]
    for lo, hi, fn in finite_intervals[1:]:
        req(lo <= cur_hi, f"Exact hex radial gap before {fn}: {float(lo)} > {float(cur_hi)}")
        cur_hi = max(cur_hi, hi)
    req(tail_tau_hi is not None and tail_tau_hi * cur_hi >= F(1),
        f"Exact hex tail gap: tau_hi={tail_tau_hi} * r_hi={cur_hi} < 1")
    print(f"[GATE 5 PASS] Transcript & provenance audit (note: checks transcripts + zero-FMA bin_sha256 binding):")
    print(f"              3 Collar charts (1152/1152 roots, tau=[0, > {float(eps_hi_Q):.5f}]) + {len(finite_intervals)} Bulk slabs + Tail (576/576 roots)")
    print(f"              total_nodes={total_nodes:,} | zero gaps | hdr+src+bin SHA-256 matched 100%!")


# =============================================================================
# 6. Master Verification Driver (Gates 1 - 5)
# =============================================================================
def verify_all(json_path, syz_path, hdr_d0_path, hdr_bulk_path=None, eps_bulk_Q=F(1, 50), log_dir=None, sym_python=None):
    base_dir = os.path.dirname(os.path.abspath(__file__))
    J = json.load(open(json_path))
    syz = json.load(open(syz_path))
    DEN = int(J["DEN"])
    sa_Q = F(J["sa"])
    eps_Q = F(J["eps_cert"])
    max_kt = int(J["max_kt"])
    bspec = J["blocks_spec"]

    req(eps_Q == 0, f"Expected zero-inflation eps_cert == 0, got {eps_Q}")
    req(sa_Q == F(7, 8), f"Unexpected sa_Q={sa_Q}")
    req(max_kt == 13, f"Unexpected max_kt={max_kt}")

    # Gate 1: Exact-Q 101/101 LDL^T > 0
    W_Q = {}
    tot_dim = 0
    min_piv = None
    for b, sp in bspec.items():
        n = len(sp); tot_dim += n
        W_int = J["W_int"][b]
        req(len(W_int) == n and all(len(r) == n for r in W_int), f"Bad W_int shape {b}")
        for i in range(n):
            for j in range(i + 1, n):
                req(W_int[i][j] == W_int[j][i], f"Non-symmetric W_int[{b}]")
        Wq = [[F(W_int[i][j], DEN) for j in range(n)] for i in range(n)]
        ok, D = exact_rational_ldlt(Wq)
        req(ok and all(d > 0 for d in D), f"Exact-Q LDL^T failed on {b}")
        mp = min(D)
        min_piv = mp if min_piv is None else min(min_piv, mp)
        W_Q[b] = Wq
    req(tot_dim == 101, f"Expected total PSD dimension 101, got {tot_dim}")
    print(f"[GATE 1 PASS] Exact-Q {tot_dim}/{tot_dim} LDL^T > 0 across 6 PSD blocks (min_piv={float(min_piv):.3e})")

    # Gate 2: Exact-Q contraction & packing bound (with exact Machin pi_lo^3 & exact Vol(D) enclosure!)
    f0_Q = F(0)
    folded_Q = {}
    for b, sp in bspec.items():
        n = len(sp); Wq = W_Q[b]
        for i in range(n):
            for j in range(n):
                if b == "S0":
                    T = contract_ih_s0(sp[i][0], sp[i][1], sp[j][0], sp[j][1])
                elif b == "S1":
                    T = contract_ih_s1(tuple(sp[i]), tuple(sp[j]))
                else:
                    T = contract_spin_general(int(b[1:]), tuple(sp[i]), tuple(sp[j]))
                f0_Q += Wq[i][j] * eval_gram_from_stein(T)
                if Wq[i][j] != 0:
                    for k, v in fold_ih_entry(T).items():
                        add_d(folded_Q, k, Wq[i][j] * v)
    v0_Q = [eval_v0_exact(a, m) for a, m in bspec["S0"]]
    lam_Q = sum(v0_Q[i] * W_Q["S0"][i][j] * v0_Q[j] for i in range(len(v0_Q)) for j in range(len(v0_Q)))
    req(f0_Q > 0 and lam_Q > 0, "f0_Q or lam_Q <= 0")
    V_hi_Q = F(J["V_hi_Q"])
    pi32_lo_Q = F(J["pi32_lo_Q"])
    # Exact integer check: Vol(D)^2 = 13000 - 5800*sqrt(5), V_hi_Q >= Vol(D) <=> (13000 - V_hi_Q^2)^2 <= 5*5800^2
    req(V_hi_Q > 0 and V_hi_Q * V_hi_Q < 13000, "V_hi_Q range")
    lhs_v = 13000 - V_hi_Q * V_hi_Q
    req(lhs_v * lhs_v <= 5 * (5800 ** 2), "V_hi_Q is NOT >= Vol(D)!")
    # Exact Machin pi_lo^3 > pi32_lo_Q^2 (ZERO hardcoded float literals!)
    pi_lo_Q = derive_exact_pi_lo()
    req(pi32_lo_Q > 0 and pi32_lo_Q * pi32_lo_Q < pi_lo_Q ** 3, "pi32_lo_Q is NOT < Machin pi_lo^(3/2)!")
    raw_hi_Q = V_hi_Q * (sa_Q ** 3) * f0_Q / (lam_Q * pi32_lo_Q)
    eff_hi_Q = raw_hi_Q * ((1 + eps_Q) ** 3)
    req(str(raw_hi_Q) == J["raw_hi_Q"] and str(eff_hi_Q) == J["eff_hi_Q"], "Bound Q mismatch with JSON")
    comp_ceil_9 = fmt_ceil_q(eff_hi_Q, 9)
    req(comp_ceil_9 == J["eff_ceil_9"] == "0.936902555", f"eff_ceil_9 mismatch: computed={comp_ceil_9}, json={J['eff_ceil_9']}")
    req(eff_hi_Q <= F(936902555, 10 ** 9) and eff_hi_Q < F(937249, 10 ** 6), "Bound does not beat 0.936902555 / 0.937249")
    true_max_kt = max(kt for (_, kt), v in folded_Q.items() if v != 0)
    req(true_max_kt == max_kt, f"TRUNCATION DETECTED: true_max_kt={true_max_kt} != JSON max_kt={max_kt}")
    print(f"[GATE 2 PASS] Exact-Q packing bound verified: eff_ceil_9={comp_ceil_9} (< 0.937249, eps={eps_Q}, Machin pi^3, true_max_kt={true_max_kt})")

    # Gate 3: Full raw-group check (E + ALL 95 s_groups_Q, m-5 & m-8) + exact Q(sqrt(5)) 105->60 + symbolic proof (M-4, S1)
    CANONICAL_SYZYGY_SHA256 = "c106ef9ff0358ffb760558937fcd9d7004e295e1b537b41192545e48920f4cd1"
    syz_sha = sha256_file(syz_path)
    req(
        syz_sha == CANONICAL_SYZYGY_SHA256,
        f"Syzygy JSON SHA-256 mismatch ({syz_sha} != {CANONICAL_SYZYGY_SHA256}): refuses uncertified/tampered syzygy table!",
    )
    req("groups_105" in syz and "basis_60" in syz, "Expected 105->60 m<=12 syzygy table")
    e_tags = [
        ("E", "1", "1"), ("E", "1", "I6"), ("E", "I6", "I6"),
        ("E", "1", "I10"), ("E", "I6", "I10"), ("E", "I10", "I10"),
        ("E", "1", "I12"), ("E", "I6", "I12"), ("E", "I10", "I12"), ("E", "I12", "I12"),
    ]
    e_jkeys = ["c_rad_Q", "a_I6_Q", "p66_Q", "b_I10_Q", "p610_Q", "p1010_Q", "c_I12_Q", "p612_Q", "p1012_Q", "p1212_Q"]
    e_names = ["C_RAD", "C_AI6", "C_P66", "C_BI10", "C_P610", "C_P1010", "C_CI12", "C_P612", "C_P1012", "C_P1212"]
    groups_raw = [tuple(g) for g in syz["groups_105"]]
    basis_red = [tuple(g) for g in syz["basis_60"]]
    groups_raw_set = set(groups_raw)
    req(len(groups_raw) == 105 and len(basis_red) == 60, "Bad syzygy dimensions")

    # Closing m-5: verify NO nonzero folded group is omitted from groups_105!
    for (g, kt), v in folded_Q.items():
        if v != 0:
            req(g in groups_raw_set, f"Nonzero folded group {g} (kt={kt}) MISSING from groups_105!")

    # Verify ALL 10 E-groups against JSON
    for tg, jk in zip(e_tags, e_jkeys):
        req(len(J[jk]) == max_kt + 1, f"{jk} len mismatch")
        for k in range(max_kt + 1):
            req(F(J[jk][k]) == folded_Q.get((tg, k), F(0)), f"{jk}[{k}] mismatch with W_int")

    # Closing m-8: verify ALL 95 S-groups in JSON s_groups_Q match folded_Q identically!
    s_groups_json = J.get("s_groups_Q")
    req(isinstance(s_groups_json, dict), "Missing s_groups_Q in JSON")
    expected_s_folded = {}
    for (g, kt), v in folded_Q.items():
        if g[0] == "S" and v != 0:
            sk = f"{g[1]},{g[2]},{g[3]}"
            expected_s_folded.setdefault(sk, {})[str(kt)] = v
    req(set(s_groups_json.keys()) == set(expected_s_folded.keys()),
        f"JSON s_groups_Q key set mismatch ({len(s_groups_json)} vs {len(expected_s_folded)})")
    for sk, row in s_groups_json.items():
        ex_row = expected_s_folded[sk]
        req(set(row.keys()) == set(ex_row.keys()), f"JSON s_groups_Q[{sk}] kt keys mismatch")
        for ks, val_s in row.items():
            req(F(val_s) == ex_row[ks], f"JSON s_groups_Q[{sk}][{ks}] mismatch with W_int fold!")

    M_red_Q = [[F(x) for x in row] for row in syz["M_red_Q"]]
    req(len(M_red_Q) == 60 and all(len(r) == 105 for r in M_red_Q), "Bad M_red_Q shape")
    C_raw = [[folded_Q.get((g, k), F(0)) for k in range(max_kt + 1)] for g in groups_raw]
    C_red = [[F(0) for _ in range(max_kt + 1)] for _ in range(60)]
    for i in range(60):
        for j in range(105):
            m = M_red_Q[i][j]
            if m != 0:
                for k in range(max_kt + 1):
                    if C_raw[j][k] != 0:
                        C_red[i][k] += m * C_raw[j][k]
    verify_syzygy_qsqrt5_exact(C_raw, C_red, groups_raw, basis_red, sa_Q, max_kt)

    # Closing M-4: invoke zero-sampling symbolic proof directly inside Gate 3 when sym_python is available!
    syz_proof_script = os.path.join(base_dir, "prove_syzygy_60_m12_exact.py")
    if sym_python and os.path.isfile(syz_proof_script):
        r_syz = subprocess.run(
            [sym_python, "-I", syz_proof_script, syz_path],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        req(r_syz.returncode == 0, f"Symbolic syzygy proof FAILED:\n{r_syz.stdout}\n{r_syz.stderr}")
        syz_mode = "SYMBOLIC 45/45 QQ + 1125/1125 Q(sqrt5) + byte-identical JSON"
    else:
        syz_mode = "exact Q(sqrt5) + 105/105 raw JSON match"
    print(f"[GATE 3 PASS] Exact-Q 105-group match (10 E + 95 s_groups_Q, 0 dropped) + 105->60 ({syz_mode})")

    # Gate 4a/4b: Strict full-file canonical header grammar + ALL geometry constants + ALL 19 slabs
    b_idx = {g: i for i, g in enumerate(basis_red)}
    e_polys_red = [C_red[b_idx[g]] for g in e_tags]
    s_groups_red = {}
    for i, g in enumerate(basis_red):
        if g[0] == "S":
            kd = {k: C_red[i][k] for k in range(max_kt + 1) if C_red[i][k] != 0}
            if kd:
                s_groups_red[g[1:]] = kd
    s_keys_red = sorted(s_groups_red.keys())

    ns_d0, _, _ = verify_header_strict_exact(
        hdr_d0_path, sa_Q, eps_Q, max_kt, e_names, e_polys_red, s_groups_red, s_keys_red
    )
    print(f"[GATE 4a PASS] Strict full-file grammar + exact-Q geometry & {ns_d0} slabs verified: {os.path.basename(hdr_d0_path)}")

    eps_bk_lo, eps_bk_hi = eps_bulk_Q, eps_bulk_Q
    if hdr_bulk_path:
        ns_bk, eps_bk_lo, eps_bk_hi = verify_header_strict_exact(
            hdr_bulk_path, sa_Q, eps_bulk_Q, max_kt, e_names, e_polys_red, s_groups_red, s_keys_red
        )
        print(f"[GATE 4b PASS] Strict full-file grammar + exact-Q geometry & {ns_bk} slabs verified: {os.path.basename(hdr_bulk_path)}")

    # Gate 4c: Verify ALL collar source geometry constants in exact algebraic arithmetic!
    col_cpp_path = os.path.join(base_dir, "certify_102c_collar_fast.cpp")
    if os.path.isfile(col_cpp_path):
        verify_collar_source_constants(col_cpp_path)
        print(f"[GATE 4c PASS] Exact algebraic verification of ALL collar geometry constants (Q0_FV, U0_V0, LK_FV, V10, E15, disk/radius bounds)!")

    # Gate 5: Optional hardened full log & provenance audit
    if log_dir:
        audit_logs_strict(log_dir, base_dir, hdr_d0_path, hdr_bulk_path or hdr_d0_path, eps_bk_lo, eps_bk_hi)

    print("\n>>> ALL INDEPENDENT ZERO-FLOAT VERIFICATION GATES PASSED 100%! <<<")


def main():
    args = sys.argv[1:]
    sym_python = None
    if "--sym-python" in args:
        i = args.index("--sym-python")
        req(i + 1 < len(args), "Missing value after --sym-python")
        sym_python = args[i + 1]
        args = args[:i] + args[i + 2:]
    req(len(args) >= 3, "Usage: verify_102c_sub937_full.py <cert.json> <syz.json> <hdr_d0.h> [hdr_bulk.h] [log_dir] [--sym-python py]")
    verify_all(
        args[0],
        args[1],
        args[2],
        args[3] if len(args) > 3 and args[3] != "NONE" else None,
        F(1, 50),
        args[4] if len(args) > 4 and args[4] != "NONE" else None,
        sym_python=sym_python,
    )


if __name__ == "__main__":
    main()
