#!/usr/bin/env python3
"""
100% SELF-CONTAINED ZERO-SAMPLING SYMBOLIC PROOF OF ALL 45 RATIONAL SYZYGIES
(105 -> 60) FOR TAO CONSTANT 102c v2 (m <= 12, Regular Dodecahedra, I_h).

Zero hardcoded paths, zero external repository imports, zero floating point:
  1. Proves F2(x) == 0, F4(x) == 0, F8(x) == 0 identically in Q(sqrt(5))[x1, x2, x3].
  2. Enumerates all 105 canonical m <= 12 I_h Stein angular groups in exact Q.
  3. Symbolically polarizes F2, F4, F8 at x = w + lam*u (||u|| = ||w|| = 1, u.w = t),
     substitutes w = R m_j (t = -nu_j), multiplies by nu_j^q for 0 <= q <= 12,
     sums over j = 1..6, and symmetrizes.
  4. Exact QQ DomainMatrix RREF proves exact rank 45 among the 105 groups, expressing
     all 45 dependent groups uniquely in exact Q as linear combinations of the 60
     canonical basis groups (10 E-groups over {1, I6, I10, I12} + 50 S-groups with
     p+d, q+d in {6, 10, 12}), with max denominator 5625 = 3^2 * 5^4.
  5. Independent exact Q(sqrt(5)) cross-check at 25 rational Cayley-transform points
     (u, R) in S^2(Q) x SO(3, Q) -> 1,125 / 1,125 exact 0 + 0*sqrt(5)!
  6. Verifies byte-identical match against shipped syzygy_60_m12_exact.json
     (or writes it when invoked with --write <out_path>).

Usage:
  python3 -I prove_syzygy_60_m12_exact.py [syzygy_60_m12_exact.json]
  python3 -I prove_syzygy_60_m12_exact.py --write <out_json_path>
"""
import fractions
import hashlib
import json
import math
import os
import sys
import time
import sympy as sp
from sympy import QQ
from sympy.polys.matrices import DomainMatrix

if not __debug__:
    raise SystemExit("Verification requires normal Python mode. Omit -O and -OO.")

F = fractions.Fraction


def req(cond, msg):
    if not cond:
        raise AssertionError(f"SYZYGY PROOF FAILED: {msg}")


# =============================================================================
# 1. Exact Q(sqrt(5)) Arithmetic & Fundamental I_h Frame Identities
# =============================================================================
class Q5:
    __slots__ = ("a", "b")

    def __init__(self, a, b=F(0)):
        self.a = a if isinstance(a, F) else F(a)
        self.b = b if isinstance(b, F) else F(b)

    def __add__(self, o):
        return Q5(self.a + o.a, self.b + o.b) if isinstance(o, Q5) else Q5(self.a + o, self.b)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        return Q5(self.a - o.a, self.b - o.b) if isinstance(o, Q5) else Q5(self.a - o, self.b)

    def __neg__(self):
        return Q5(-self.a, -self.b)

    def __mul__(self, o):
        if isinstance(o, Q5):
            return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)
        return Q5(self.a * o, self.b * o)

    def __rmul__(self, o):
        return self.__mul__(o)

    def inv(self):
        den = self.a * self.a - 5 * self.b * self.b
        return Q5(self.a / den, -self.b / den)

    def __pow__(self, n):
        r = Q5(1, 0)
        base = self
        k = n
        while k > 0:
            if k & 1:
                r = r * base
            base = base * base
            k >>= 1
        return r

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt5)"


PHI_Q5 = Q5(F(1, 2), F(1, 2))
L2_Q5 = Q5(F(5, 2), F(1, 2))       # 1 + phi^2 = (5 + sqrt(5))/2
INV_L2_Q5 = L2_Q5.inv()            # (5 - sqrt(5))/10

M6_TILDE_Q5 = [
    [Q5(0), Q5(-1), -PHI_Q5],
    [Q5(-1), -PHI_Q5, Q5(0)],
    [-PHI_Q5, Q5(0), Q5(-1)],
    [Q5(0), Q5(-1), PHI_Q5],
    [Q5(-1), PHI_Q5, Q5(0)],
    [PHI_Q5, Q5(0), Q5(-1)],
]


def step1_prove_fundamental_frame_identities():
    """Prove F2(x) == 0, F4(x) == 0, F8(x) == 0 identically in Q(sqrt(5))[x1, x2, x3]."""
    x1, x2, x3 = sp.symbols("x1 x2 x3")
    s5 = sp.sqrt(5)
    phi = (1 + s5) / 2
    L2 = sp.expand(1 + phi ** 2)
    inv_L2 = (5 - s5) / 10
    req(sp.expand(L2 * inv_L2) == 1, "L2 * inv_L2 != 1")

    m_tilde = [
        (sp.Integer(0), sp.Integer(-1), -phi),
        (sp.Integer(-1), -phi, sp.Integer(0)),
        (-phi, sp.Integer(0), sp.Integer(-1)),
        (sp.Integer(0), sp.Integer(-1), phi),
        (sp.Integer(-1), phi, sp.Integer(0)),
        (phi, sp.Integer(0), sp.Integer(-1)),
    ]
    dots = [a * x1 + b * x2 + c * x3 for (a, b, c) in m_tilde]
    r2 = x1 ** 2 + x2 ** 2 + x3 ** 2

    def I_even(k):
        return sp.expand(sum(d ** k for d in dots) * (inv_L2 ** (k // 2)))

    I2 = I_even(2)
    I4 = I_even(4)
    I6 = I_even(6)
    I8 = I_even(8)

    F2 = sp.expand(I2 - 2 * r2)
    F4 = sp.expand(I4 - sp.Rational(6, 5) * r2 ** 2)
    F8 = sp.expand(I8 - sp.Rational(28, 15) * r2 * I6 + sp.Rational(14, 15) * r2 ** 4)
    req(F2 == 0, f"F2 != 0: {F2}")
    req(F4 == 0, f"F4 != 0: {F4}")
    req(F8 == 0, f"F8 != 0: {F8}")

    for i, (a, b, c) in enumerate(m_tilde):
        req(sp.simplify((a ** 2 + b ** 2 + c ** 2) / L2) == 1, f"m_{i} not unit")
        for j in range(i + 1, 6):
            a2, b2, c2 = m_tilde[j]
            dp = sp.simplify(((a * a2 + b * b2 + c * c2) ** 2) / (L2 ** 2))
            req(dp == sp.Rational(1, 5), f"(m_{i}.m_{j})^2 != 1/5: {dp}")


# =============================================================================
# 2. Pure-Stdlib Exact-Q Enumeration of the 105 m<=12 Stein Angular Groups
# =============================================================================
def _double_fact(n):
    r = 1
    while n > 1:
        r *= n
        n -= 2
    return r


def _add_d(d, k, v):
    if v == 0:
        return
    nv = d.get(k, F(0)) + v
    if nv == 0:
        d.pop(k, None)
    else:
        d[k] = nv


_POLY1D_CACHE = {}


def _poly1d_F(m):
    if m not in _POLY1D_CACHE:
        _POLY1D_CACHE[m] = {
            m - 2 * k: F(math.comb(m, 2 * k) * _double_fact(2 * k - 1), 2 ** k)
            for k in range(m // 2 + 1)
        }
    return _POLY1D_CACHE[m]


def _poly1d_deriv(P, d):
    cur = dict(P)
    for _ in range(d):
        cur = {p - 1: v * F(p) for p, v in cur.items() if p > 0}
    return cur


def _stein_reduce(init_st):
    st = dict(init_st)
    while True:
        nxt = {}
        ch = False
        for (ks, p, q, d, atu, bt2, mm, nn), v in st.items():
            if atu > 0:
                ch = True
                if atu >= 2:
                    _add_d(nxt, (ks + 1, p, q, d, atu - 2, bt2, mm, nn), F(atu - 1, 2) * v)
                if bt2 >= 1:
                    _add_d(nxt, (ks, p, q, d, atu, bt2 - 1, mm, nn), F(bt2) * v)
                if mm >= 1:
                    _add_d(nxt, (ks, p + 1, q, d, atu - 1, bt2, mm - 1, nn), F(mm, 2) * v)
                if nn >= 1:
                    _add_d(nxt, (ks, p, q + 1, d, atu - 1, bt2, mm, nn - 1), F(-nn, 2) * v)
            elif bt2 > 0:
                ch = True
                _add_d(nxt, (ks, p, q, d, 0, bt2 - 1, mm, nn), F(3 + 2 * (bt2 - 1) + mm + nn, 2) * v)
                if mm >= 1:
                    _add_d(nxt, (ks, p + 1, q, d, 0, bt2 - 1, mm - 1, nn), F(-mm, 2) * v)
                if nn >= 1:
                    _add_d(nxt, (ks, p, q + 1, d, 0, bt2 - 1, mm, nn - 1), F(-nn, 2) * v)
            else:
                _add_d(nxt, (ks, p, q, d, 0, 0, mm, nn), v)
        st = nxt
        if not ch:
            break
    out = {}
    for (ks, p0, q0, d0, _, _, mm, nn), v in st.items():
        Fm = _poly1d_F(mm)
        Fn = _poly1d_F(nn)
        for dd in range(min(mm, nn) + 1):
            fac = F(1, (2 ** dd) * math.factorial(dd))
            for pm, vpm in _poly1d_deriv(Fm, dd).items():
                for qn, vqn in _poly1d_deriv(Fn, dd).items():
                    _add_d(out, (ks, p0 + pm, q0 + qn, d0 + dd), v * fac * vpm * vqn)
    return out


def _mul_r2_factors(st, a_pow, b_pow):
    for _ in range(a_pow):
        nxt = {}
        for (ks, p, q, d, atu, bt2, mm, nn), v in st.items():
            _add_d(nxt, (ks + 1, p, q, d, atu, bt2, mm, nn), v)
            _add_d(nxt, (ks, p, q, d, atu + 1, bt2, mm, nn), F(2) * v)
            _add_d(nxt, (ks, p, q, d, atu, bt2 + 1, mm, nn), v)
        st = nxt
    for _ in range(b_pow):
        nxt = {}
        for (ks, p, q, d, atu, bt2, mm, nn), v in st.items():
            _add_d(nxt, (ks + 1, p, q, d, atu, bt2, mm, nn), v)
            _add_d(nxt, (ks, p, q, d, atu + 1, bt2, mm, nn), F(-2) * v)
            _add_d(nxt, (ks, p, q, d, atu, bt2 + 1, mm, nn), v)
        st = nxt
    return st


def _monic_legendre_coeffs(ell):
    res = []
    for t in range(ell // 2 + 1):
        denom = (2 ** t) * math.factorial(t)
        for j in range(1, t + 1):
            denom *= 2 * ell - 2 * j + 1
        res.append((ell - 2 * t, F((-1) ** t * math.factorial(ell), math.factorial(ell - 2 * t) * denom)))
    return res


def _expand_single_ih(p):
    if p == 0:   return [("1", 0, F(6))]
    if p == 2:   return [("1", 1, F(2))]
    if p == 4:   return [("1", 2, F(6, 5))]
    if p == 6:   return [("I6", 0, F(1))]
    if p == 8:   return [("I6", 1, F(28, 15)), ("1", 4, F(-14, 15))]
    if p == 10:  return [("I10", 0, F(1))]
    if p == 12:  return [("I12", 0, F(1))]
    raise ValueError(f"Unsupported single power p={p}")


def _fold_ih_keys(Tdict, out_groups):
    order = {"1": 0, "I6": 1, "I10": 2, "I12": 3}

    def add_e(t1, t2):
        if order[t1] > order[t2]:
            t1, t2 = t2, t1
        out_groups.add(("E", t1, t2))

    def add_single(p):
        for tp, _, _ in _expand_single_ih(p):
            out_groups.add(("E", "1", "1") if tp == "1" else ("E", "1", tp))

    for (ks, p, q, d), c in Tdict.items():
        if c == 0:
            continue
        if d == 0:
            for tu, _, _ in _expand_single_ih(p):
                for tv, _, _ in _expand_single_ih(q):
                    add_e(tu, tv)
        elif d == 1 and (p == 1 or q == 1):
            if p == 1 and q == 1:
                out_groups.add(("E", "1", "1"))
            elif p == 1:
                add_single(q + 1)
            else:
                add_single(p + 1)
        elif d == 2 and (p == 0 or q == 0):
            if p == 0 and q == 0:
                out_groups.add(("E", "1", "1"))
            elif p == 0:
                add_single(q)
            else:
                add_single(p)
        elif d == 4 and (p == 0 or q == 0):
            if p == 0 and q == 0:
                out_groups.add(("E", "1", "1"))
            elif p == 0:
                add_single(q)
            else:
                add_single(p)
        else:
            a, b = min(p, q), max(p, q)
            out_groups.add(("S", a, b, d))


def enumerate_m12_groups_105():
    bspec = {
        "S0": [[a, 0] for a in range(7)] + [[a, 6] for a in range(4)] + [[a, 10] for a in range(2)] + [[0, 12]],
        "S1": (
            [["g", a, 1] for a in range(7)]
            + [["g", a, 5] for a in range(5)]
            + [["eg1", a, 6] for a in range(4)]
            + [["g", a, 9] for a in range(3)]
            + [["eg1", a, 10] for a in range(2)]
            + [["g", a, 11] for a in range(2)]
        ),
        "S5": [[a, 1] for a in range(7)] + [[a, 3] for a in range(6)] + [[a, 5] for a in range(5)] + [[a, 7] for a in range(4)],
        "S6": [[a, 0] for a in range(7)] + [[a, 2] for a in range(6)] + [[a, 4] for a in range(5)] + [[a, 6] for a in range(4)],
        "S10": [[a, 0] for a in range(7)] + [[a, 2] for a in range(6)],
        "S12": [[a, 0] for a in range(7)],
    }
    gset = set()
    for b, sp_list in bspec.items():
        n = len(sp_list)
        for j in range(n):
            for i in range(j + 1):
                if b == "S0":
                    a1, m1 = sp_list[i]; a2, m2 = sp_list[j]
                    T = _stein_reduce(_mul_r2_factors({(0, 0, 0, 0, 0, 0, m1, m2): F(1)}, a1, a2))
                elif b == "S1":
                    t1, a1, m1 = sp_list[i]; t2, a2, m2 = sp_list[j]
                    if t1 == "g" and t2 == "g":
                        st = {(0, 0, 0, 1, 0, 0, m1, m2): F(1)}
                    elif t1 == "eg1" and t2 == "eg1":
                        st = {(0, 0, 0, 0, 0, 1, m1, m2): F(1), (1, 0, 0, 0, 0, 0, m1, m2): F(-1)}
                    elif t1 == "eg1" and t2 == "g":
                        st = {(0, 0, 0, 0, 0, 0, m1, m2 + 1): F(1), (0, 0, 1, 0, 0, 0, m1, m2): F(-2)}
                    else:
                        st = {(0, 0, 0, 0, 0, 0, m1 + 1, m2): F(1), (0, 1, 0, 0, 0, 0, m1, m2): F(-2)}
                    T = _stein_reduce(_mul_r2_factors(st, a1, a2))
                else:
                    ell = int(b[1:])
                    a1, k1 = sp_list[i]; a2, k2 = sp_list[j]
                    st = {}
                    for d0, alpha_t in _monic_legendre_coeffs(ell):
                        _add_d(st, (0, 0, 0, d0, 0, 0, k1, k2), alpha_t)
                    T = _stein_reduce(_mul_r2_factors(st, a1, a2))
                _fold_ih_keys(T, gset)
    return sorted(gset, key=lambda g: (0 if g[0] == "E" else 1, g))


def eval_group_exact_q5(g, u_q5, R_q5):
    v_q5 = [
        -(R_q5[0][j] * u_q5[0] + R_q5[1][j] * u_q5[1] + R_q5[2][j] * u_q5[2])
        for j in range(3)
    ]
    mu_t = [M6_TILDE_Q5[i][0] * u_q5[0] + M6_TILDE_Q5[i][1] * u_q5[1] + M6_TILDE_Q5[i][2] * u_q5[2] for i in range(6)]
    nu_t = [M6_TILDE_Q5[j][0] * v_q5[0] + M6_TILDE_Q5[j][1] * v_q5[1] + M6_TILDE_Q5[j][2] * v_q5[2] for j in range(6)]

    def I_k(arr, k):
        if k == 0:
            return Q5(1)
        s = Q5(0)
        for val in arr:
            s = s + (val ** k)
        return s * (INV_L2_Q5 ** (k // 2))

    if g[0] == "E":
        deg_map = {"1": 0, "I6": 6, "I10": 10, "I12": 12}
        d1, d2 = deg_map[g[1]], deg_map[g[2]]
        a1, b1 = I_k(mu_t, d1), I_k(nu_t, d2)
        if g[1] == g[2]:
            return a1 * b1
        a2, b2 = I_k(mu_t, d2), I_k(nu_t, d1)
        return a1 * b1 + a2 * b2
    else:
        _, p, q, d = g
        Rm = [
            [
                R_q5[r][0] * M6_TILDE_Q5[j][0] + R_q5[r][1] * M6_TILDE_Q5[j][1] + R_q5[r][2] * M6_TILDE_Q5[j][2]
                for r in range(3)
            ]
            for j in range(6)
        ]
        scale = INV_L2_Q5 ** ((p + q) // 2 + d)
        s = Q5(0)
        for i in range(6):
            mi = M6_TILDE_Q5[i]
            mp = mu_t[i] ** p
            mq = mu_t[i] ** q
            for j in range(6):
                cij = mi[0] * Rm[j][0] + mi[1] * Rm[j][1] + mi[2] * Rm[j][2]
                cd = cij ** d
                if p == q:
                    s = s + mp * (nu_t[j] ** p) * cd
                else:
                    s = s + (mp * (nu_t[j] ** q) + mq * (nu_t[j] ** p)) * cd
        return s * scale


def prove_syzygy_60_m12():
    t0 = time.time()
    step1_prove_fundamental_frame_identities()

    groups = enumerate_m12_groups_105()
    req(len(groups) == 105, f"Expected 105 groups, got {len(groups)}")
    e_tags = [
        ("E", "1", "1"), ("E", "1", "I6"), ("E", "I6", "I6"),
        ("E", "1", "I10"), ("E", "I6", "I10"), ("E", "I10", "I10"),
        ("E", "1", "I12"), ("E", "I6", "I12"), ("E", "I10", "I12"), ("E", "I12", "I12"),
    ]
    req(set(e_tags) == set(g for g in groups if g[0] == "E"), "E-tag set mismatch")

    def expand_I_single(k):
        if k == 0:  return {"1": F(6)}
        if k == 2:  return {"1": F(2)}
        if k == 4:  return {"1": F(6, 5)}
        if k == 6:  return {"I6": F(1)}
        if k == 8:  return {"I6": F(28, 15), "1": F(-14, 15)}
        if k == 10: return {"I10": F(1)}
        if k == 12: return {"I12": F(1)}
        raise ValueError(k)

    e_order = {"1": 0, "I6": 1, "I10": 2, "I12": 3}

    def sym_U_to_dict(p, q, d):
        res = {}
        if d == 0:
            eu, ev = expand_I_single(p), expand_I_single(q)
            for tu, cu in eu.items():
                for tv, cv in ev.items():
                    c = cu * cv
                    if tu == tv:
                        tg = ("E", tu, tv); res[tg] = res.get(tg, F(0)) + 2 * c
                    else:
                        t1, t2 = (tu, tv) if e_order[tu] < e_order[tv] else (tv, tu)
                        tg = ("E", t1, t2); res[tg] = res.get(tg, F(0)) + c
        else:
            a, b = (p, q) if p <= q else (q, p)
            res[("S", a, b, d)] = F(2) if a == b else F(1)
        return {k: v for k, v in res.items() if v != 0}

    lam, t = sp.symbols("lam t")
    Q_norm = 1 + 2 * t * lam + lam ** 2
    two_vec_ids = []
    poly_2 = sp.Poly(-2 * Q_norm, lam)
    for p in range(3):
        it = [(F(math.comb(2, p)), ("T", p, 2 - p), 0)]
        for (tp,), cv in sp.Poly(poly_2.nth(p), t).terms():
            it.append((F(int(cv.p), int(cv.q)), ("1",), tp))
        two_vec_ids.append(it)
    poly_4 = sp.Poly(-sp.Rational(6, 5) * Q_norm ** 2, lam)
    for p in range(5):
        it = [(F(math.comb(4, p)), ("T", p, 4 - p), 0)]
        for (tp,), cv in sp.Poly(poly_4.nth(p), t).terms():
            it.append((F(int(cv.p), int(cv.q)), ("1",), tp))
        two_vec_ids.append(it)
    poly_8 = sp.Poly(sp.Rational(14, 15) * Q_norm ** 4, lam)
    for p in range(9):
        it = [(F(math.comb(8, p)), ("T", p, 8 - p), 0)]
        for sh, tp, ml in [(0, 0, F(-28, 15)), (1, 1, F(-56, 15)), (2, 0, F(-28, 15))]:
            r = p - sh
            if 0 <= r <= 6:
                it.append((ml * math.comb(6, r), ("T", r, 6 - r), tp))
        for (tp,), cv in sp.Poly(poly_8.nth(p), t).terms():
            it.append((F(int(cv.p), int(cv.q)), ("1",), tp))
        two_vec_ids.append(it)

    derived = []
    all_syms = set(groups)
    for it in two_vec_ids:
        for q in range(0, 13):
            ok = True
            for _, tg, tp in it:
                if tg[0] == "1":
                    if (q + tp) % 2 != 0 or (q + tp) > 12:
                        ok = False; break
                else:
                    _, pT, dT = tg
                    if (q + tp + dT) % 2 != 0 or (q + tp + dT) > 12 or (pT + dT) > 12:
                        ok = False; break
            if not ok:
                continue
            rel = {}
            for cf, tg, tp in it:
                sgn = F(-1) if (tp % 2 == 1) else F(1)
                td = sym_U_to_dict(0, q + tp, 0) if tg[0] == "1" else sym_U_to_dict(tg[1], q + tp, tg[2])
                mult = cf * sgn * (F(1, 6) if tg[0] == "1" else F(1))
                for k, v in td.items():
                    nv = rel.get(k, F(0)) + mult * v
                    if nv == 0:
                        rel.pop(k, None)
                    else:
                        rel[k] = nv
            if rel:
                derived.append(rel)
                all_syms.update(rel.keys())

    basis_60 = list(e_tags) + sorted(
        [g for g in groups if g[0] == "S" and (g[1] + g[3]) in (6, 10, 12) and (g[2] + g[3]) in (6, 10, 12)]
    )
    req(len(basis_60) == 60, f"Expected 60 basis groups, got {len(basis_60)}")
    dep_45 = [g for g in groups if g not in basis_60]
    req(len(dep_45) == 45, f"Expected 45 dependent groups, got {len(dep_45)}")
    extra = sorted([s for s in all_syms if s not in groups])
    cols = extra + dep_45 + basis_60
    cidx = {s: i for i, s in enumerate(cols)}
    rdict = {i: {cidx[k]: QQ(v.numerator, v.denominator) for k, v in rel.items()} for i, rel in enumerate(derived)}
    dm = DomainMatrix(rdict, (len(derived), len(cols)), QQ)
    rref_dm, pivs = dm.rref()
    n_ext = len(extra)
    req(len([p for p in pivs if n_ext <= p < n_ext + 45]) == 45, "Did not obtain 45 dependent pivots")
    req(len([p for p in pivs if p >= n_ext + 45]) == 0, "Unexpected relation among basis_60")

    rref_dok = rref_dm.to_dok()
    piv_row = {p: r for r, p in enumerate(pivs)}
    M_red_Q = [[F(0) for _ in range(105)] for _ in range(60)]
    b60_pos = {g: i for i, g in enumerate(basis_60)}
    max_den = 1
    syzygies_out = []
    for j, g in enumerate(groups):
        if g in b60_pos:
            M_red_Q[b60_pos[g]][j] = F(1)
        else:
            r = piv_row[cidx[g]]
            terms = {}
            for i, bg in enumerate(basis_60):
                val = rref_dok.get((r, cidx[bg]), QQ(0))
                if val != 0:
                    qval = -F(int(val.numerator), int(val.denominator))
                    M_red_Q[i][j] = qval
                    terms[str(bg)] = str(qval)
                    if qval.denominator > max_den:
                        max_den = qval.denominator
            syzygies_out.append({"dep": list(g), "expr": terms})

    print(f"[SYZYGY 1/3 PASS] F2 == F4 == F8 == 0 identically in Q(sqrt(5))[x1,x2,x3]; 45/45 exact QQ syzygies (105 -> 60), max_den={max_den} ({time.time()-t0:.2f}s)")

    # Independent Exact Q(sqrt(5)) Cayley cross-check on 25 rational points!
    n_chk = 0
    for k in range(1, 26):
        a, b = F(k, 7), F(2 * k - 5, 11)
        d_u = 1 + a * a + b * b
        u_q = [Q5(2 * a / d_u), Q5(2 * b / d_u), Q5((1 - a * a - b * b) / d_u)]
        t1, t2, t3 = F(k % 5 - 2, 7), F((k * 3) % 7 - 3, 11), F((k * 5) % 9 - 4, 13)
        den = 1 + t1 * t1 + t2 * t2 + t3 * t3
        R_q = [
            [Q5((1 + t1 * t1 - t2 * t2 - t3 * t3) / den), Q5(2 * (t1 * t2 - t3) / den), Q5(2 * (t1 * t3 + t2) / den)],
            [Q5(2 * (t1 * t2 + t3) / den), Q5((1 - t1 * t1 + t2 * t2 - t3 * t3) / den), Q5(2 * (t2 * t3 - t1) / den)],
            [Q5(2 * (t1 * t3 - t2) / den), Q5(2 * (t2 * t3 + t1) / den), Q5((1 - t1 * t1 - t2 * t2 + t3 * t3) / den)],
        ]
        vals_105 = [eval_group_exact_q5(g, u_q, R_q) for g in groups]
        vals_60 = [eval_group_exact_q5(bg, u_q, R_q) for bg in basis_60]
        for j, g in enumerate(groups):
            if g in b60_pos:
                continue
            rhs = Q5(0)
            for i in range(60):
                if M_red_Q[i][j] != 0:
                    rhs = rhs + M_red_Q[i][j] * vals_60[i]
            diff = vals_105[j] - rhs
            req(diff.is_zero(), f"Syzygy mismatch on {g} at pt {k}: {diff}")
            n_chk += 1
    print(f"[SYZYGY 2/3 PASS] Exact Q(sqrt(5)) Cayley cross-check: {n_chk}/{n_chk} = 100.00% exact 0 + 0*sqrt(5)! ({time.time()-t0:.2f}s)")

    out = {
        "n_raw_groups": 105,
        "n_basis_groups": 60,
        "n_syzygies": 45,
        "max_den": max_den,
        "groups_105": [list(g) for g in groups],
        "basis_60": [list(g) for g in basis_60],
        "M_red_Q": [[str(v) for v in row] for row in M_red_Q],
        "syzygies": syzygies_out,
    }
    return out


def main():
    base = os.path.dirname(os.path.abspath(__file__))
    out = prove_syzygy_60_m12()
    raw_bytes = json.dumps(out, indent=2).encode("utf-8")
    gen_sha = hashlib.sha256(raw_bytes).hexdigest()

    if len(sys.argv) >= 3 and sys.argv[1] == "--write":
        out_path = sys.argv[2]
        with open(out_path, "wb") as fp:
            fp.write(raw_bytes)
        print(f"[SYZYGY 3/3 PASS] Wrote {out_path} (sha256={gen_sha})")
        return

    ref_path = sys.argv[1] if len(sys.argv) >= 2 else os.path.join(base, "syzygy_60_m12_exact.json")
    req(os.path.isfile(ref_path), f"Missing reference syzygy JSON: {ref_path}")
    ref_bytes = open(ref_path, "rb").read()
    ref_sha = hashlib.sha256(ref_bytes).hexdigest()
    req(
        raw_bytes == ref_bytes,
        f"Regenerated syzygy JSON differs from {ref_path}: gen_sha={gen_sha} != ref_sha={ref_sha}",
    )
    print(f"[SYZYGY 3/3 PASS] Byte-identical SHA-256 match with {os.path.basename(ref_path)} (sha256={ref_sha})!")


if __name__ == "__main__":
    main()
