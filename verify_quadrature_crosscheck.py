#!/usr/bin/env python3
"""
Independent High-Precision (40-digit Decimal + mpmath) 15^3 Gauss-Hermite Quadrature
Cross-Check & Exact-Q Machin pi^3 / Vol(D) Derivation for Tao Constant 102c v2
(Regular Dodecahedra, I_h, delta <= 0.936902555 at eps = 0).

Non-circular verification of the Stein-Legendre contraction and Cohn-Elkies normalization:
  1. Independently derives exact-Q bounds on pi (Machin's formula) and
     Vol(D) = sqrt(13000 - 5800*sqrt(5)).
  2. Directly constructs the explicit basis functions phi_i in L^2(R^3; V_ell) for ALL 6
     PSD blocks (S0, S1, S5, S6, S10, S12) and evaluates the positive-type convolution
     Gram form f(x, R) via 15^3 tensor-product Gauss-Hermite quadrature (algebraically exact
     up to polynomial degree 2*15 - 1 = 29 >= max integrand degree 26!) in 40-digit
     C-accelerated Decimal arithmetic (eliminating float64 cancellation from cond(W) ~ 1e16!).
  3. Verifies:
       - f(0, I), hat{f}(0), and the Cohn-Elkies packing bound raw_hi_Q / eff_hi_Q to < 1e-12.
       - Pointwise identity P_quad(x, R) == P_raw_105(x, R) == P_red_60(x, R) to < 1e-12
         across 12 critical & generic SO(3) poses (including face-face contact, vertex-face,
         edge-edge, V_I boundary, generic bulk, AND the blind referee's worst admissible EE
         contact pose at r = 2.3677492669904177 with P = -0.0023009266442575).
"""
import decimal
import fractions
import json
import math
import os
import sys
import mpmath

if not __debug__:
    raise SystemExit("Verification requires normal Python mode. Omit -O and -OO.")

F = fractions.Fraction
D = decimal.Decimal
decimal.getcontext().prec = 45
mpmath.mp.dps = 50


def check(cond, msg):
    if not cond:
        raise SystemExit(f"QUADRATURE CROSS-CHECK FAIL: {msg}")


def to_D(val):
    if isinstance(val, D):
        return val
    if isinstance(val, F):
        return D(val.numerator) / D(val.denominator)
    if isinstance(val, int):
        return D(val)
    return D(str(val))


def exact_arctan_bounds(inv_x, n_pairs):
    s = F(0)
    for k in range(2 * n_pairs):
        s += F((-1) ** k, (2 * k + 1) * (inv_x ** (2 * k + 1)))
    return s, s + F(1, (4 * n_pairs + 1) * (inv_x ** (4 * n_pairs + 1)))


def derive_exact_pi_bounds():
    a5_lo, a5_hi = exact_arctan_bounds(5, 16)
    a239_lo, a239_hi = exact_arctan_bounds(239, 6)
    return 16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo


def gauss_hermite_highprec(n=15):
    """Compute n-point Gauss-Hermite nodes & normalized weights (sum w_i = 1 for pi^{-1/2} exp(-t^2))
    to 45 decimal digits via Golub-Welsch symmetric tridiagonal eigendecomposition in mpmath."""
    J = mpmath.zeros(n, n)
    for i in range(n - 1):
        v = mpmath.sqrt(mpmath.mpf(i + 1) / 2)
        J[i, i + 1] = v
        J[i + 1, i] = v
    evals, evecs = mpmath.eigsy(J)
    nodes = [D(mpmath.nstr(evals[i], 45)) for i in range(n)]
    weights = [D(mpmath.nstr(evecs[0, i] ** 2, 45)) for i in range(n)]
    # Verify exact normalization sum(weights) == 1
    check(abs(sum(weights) - D(1)) < D("1e-40"), "GH weights do not sum to 1")
    return nodes, weights


def monic_legendre_D(ell, x):
    p_prev = D(1)
    if ell == 0:
        return p_prev
    p_curr = x
    for n in range(1, ell):
        p_next = (D(2 * n + 1) * x * p_curr - D(n) * p_prev) / D(n + 1)
        p_prev, p_curr = p_curr, p_next
    lead = D(math.factorial(2 * ell)) / D((2 ** ell) * (math.factorial(ell) ** 2))
    return p_curr / lead


S5_D = D(5).sqrt()
PHI_D = (D(1) + S5_D) / D(2)
L_D = (D(1) + PHI_D * PHI_D).sqrt()
M6_D = [
    [D(0), -D(1) / L_D, -PHI_D / L_D],
    [-D(1) / L_D, -PHI_D / L_D, D(0)],
    [-PHI_D / L_D, D(0), -D(1) / L_D],
    [D(0), -D(1) / L_D, PHI_D / L_D],
    [-D(1) / L_D, PHI_D / L_D, D(0)],
    [PHI_D / L_D, D(0), -D(1) / L_D],
]


def dot3_D(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def mv_D(R, v):
    return [dot3_D(R[i], v) for i in range(3)]


def mtv_D(R, v):
    return [R[0][j] * v[0] + R[1][j] * v[1] + R[2][j] * v[2] for j in range(3)]


def eval_cert_poly_105_and_60_D(cert, syz, u, R, r):
    sa = to_D(F(cert["sa"]))
    s = (sa * r) ** 2
    max_kt = int(cert["max_kt"])
    sp = [D(1)]
    for _ in range(max_kt):
        sp.append(sp[-1] * s)
    v = [-x for x in mtv_D(R, u)]
    mu = [dot3_D(M6_D[i], u) for i in range(6)]
    mv = [dot3_D(M6_D[j], v) for j in range(6)]
    RM6 = [mv_D(R, M6_D[j]) for j in range(6)]
    M = [[dot3_D(M6_D[i], RM6[j]) for j in range(6)] for i in range(6)]
    i6u = sum(x ** 6 for x in mu); i10u = sum(x ** 10 for x in mu); i12u = sum(x ** 12 for x in mu)
    i6v = sum(x ** 6 for x in mv); i10v = sum(x ** 10 for x in mv); i12v = sum(x ** 12 for x in mv)
    g_val = {
        ("E", "1", "1"): D(1),
        ("E", "1", "I6"): i6u + i6v,
        ("E", "I6", "I6"): i6u * i6v,
        ("E", "1", "I10"): i10u + i10v,
        ("E", "I6", "I10"): i6u * i10v + i10u * i6v,
        ("E", "I10", "I10"): i10u * i10v,
        ("E", "1", "I12"): i12u + i12v,
        ("E", "I6", "I12"): i6u * i12v + i12u * i6v,
        ("E", "I10", "I12"): i10u * i12v + i12u * i10v,
        ("E", "I12", "I12"): i12u * i12v,
    }
    e_jkeys = [
        ("c_rad_Q", ("E", "1", "1")), ("a_I6_Q", ("E", "1", "I6")), ("p66_Q", ("E", "I6", "I6")),
        ("b_I10_Q", ("E", "1", "I10")), ("p610_Q", ("E", "I6", "I10")), ("p1010_Q", ("E", "I10", "I10")),
        ("c_I12_Q", ("E", "1", "I12")), ("p612_Q", ("E", "I6", "I12")), ("p1012_Q", ("E", "I10", "I12")),
        ("p1212_Q", ("E", "I12", "I12")),
    ]
    groups_105 = [tuple(g) for g in syz["groups_105"]]
    basis_60 = [tuple(g) for g in syz["basis_60"]]
    def pow_D(x, k):
        return D(1) if k == 0 else (x ** k)

    for g in groups_105:
        if g[0] == "S":
            _, p, q, d = g
            s1 = D(0)
            for i in range(6):
                mup = pow_D(mu[i], p)
                muq = pow_D(mu[i], q)
                for j in range(6):
                    md = pow_D(M[i][j], d)
                    if p == q:
                        s1 += mup * pow_D(mv[j], p) * md
                    else:
                        s1 += (mup * pow_D(mv[j], q) + muq * pow_D(mv[j], p)) * md
            g_val[g] = s1

    c_raw = {g: [D(0)] * (max_kt + 1) for g in groups_105}
    for jk, tg in e_jkeys:
        c_raw[tg] = [to_D(F(c)) for c in cert[jk]]
    for sk, row in cert["s_groups_Q"].items():
        p, q, d = [int(x) for x in sk.split(",")]
        arr = [D(0)] * (max_kt + 1)
        for k_s, v_s in row.items():
            arr[int(k_s)] = to_D(F(v_s))
        c_raw[("S", p, q, d)] = arr

    poly_raw = [sum(c_raw[g][k] * sp[k] for k in range(max_kt + 1)) for g in groups_105]
    p_105 = sum(g_val[g] * poly_raw[j] for j, g in enumerate(groups_105))

    p_60 = D(0)
    for i, bg in enumerate(basis_60):
        row = syz["M_red_Q"][i]
        red_poly = D(0)
        for j, m_s in enumerate(row):
            if m_s != "0":
                red_poly += to_D(F(m_s)) * poly_raw[j]
        p_60 += g_val[bg] * red_poly
    return p_105, p_60


def eval_gram_quadrature_D(cert, W_D, x_vec, R, gh_nodes, gh_weights):
    """Direct 15^3 tensor-product Gauss-Hermite quadrature in 45-digit Decimal."""
    sa = to_D(F(cert["sa"]))
    xt = [sa * x_vec[c] for c in range(3)]
    n = len(gh_nodes)

    # Precompute K_mat[ell][a][b] = tilde{P}_ell(m_a . R m_b)
    RM6 = [mv_D(R, M6_D[b]) for b in range(6)]
    dots = [[dot3_D(M6_D[a], RM6[b]) for b in range(6)] for a in range(6)]
    K_mats = {
        ell: [[monic_legendre_D(ell, dots[a][b]) for b in range(6)] for a in range(6)]
        for ell in (5, 6, 10, 12)
    }

    sp_s0 = cert["blocks_spec"]["S0"]
    sp_s1 = cert["blocks_spec"]["S1"]
    spin_specs = [(b, int(b[1:]), cert["blocks_spec"][b]) for b in ("S5", "S6", "S10", "S12")]

    # Compute L^T * W? Even faster: at each 3D quadrature node q, compute
    #   sum_{i,j} W_{ij} <phi_i(z1), rho_ell(R) phi_j(z2)>
    #   = sum_c < (sum_i W_{ij} phi_i(z1)), ... > -> O(n_b^2) per node? No! Even better:
    #   Accumulate G_b[i][j] += w3 * <phi_i(z1), rho_ell(R) phi_j(z2)>? No, for spin blocks
    #   we accumulate per-node inner product via a_vec @ (W_b @ b_vec) in O(n_b^2) only if small,
    #   OR even better: for each spin block, factor over the 6 axes:
    #     sum_{a,b} K_mat[a][b] * (sum_i A_i[a] * (sum_j W_{ij} B_j[b])) —
    #   Notice A_i[a] = r2_1^p * p1_a^k! Precompute (W_b @ B_j) takes 15^3 * 22 * 6 = 445k ops — super fast!
    W_S0 = W_D["S0"]; n0 = len(sp_s0)
    W_S1 = W_D["S1"]; n1 = len(sp_s1)
    W_sp = {b: W_D[b] for b, _, _ in spin_specs}

    total_P = D(0)
    R00, R01, R02 = R[0]
    R10, R11, R12 = R[1]
    R20, R21, R22 = R[2]
    xt0, xt1, xt2 = xt

    # Pre-unpack M6 for speed
    m6_0 = [M6_D[a][0] for a in range(6)]
    m6_1 = [M6_D[a][1] for a in range(6)]
    m6_2 = [M6_D[a][2] for a in range(6)]

    # Factor out outer loops over i,j,k
    for ix in range(n):
        tx = gh_nodes[ix]; wx = gh_weights[ix]
        z1_0 = tx + xt0; d_0 = tx - xt0
        for iy in range(n):
            ty = gh_nodes[iy]; wxy = wx * gh_weights[iy]
            z1_1 = ty + xt1; d_1 = ty - xt1
            for iz in range(n):
                tz = gh_nodes[iz]; w3 = wxy * gh_weights[iz]
                z1_2 = tz + xt2; d_2 = tz - xt2
                z2_0 = R00 * d_0 + R10 * d_1 + R20 * d_2
                z2_1 = R01 * d_0 + R11 * d_1 + R21 * d_2
                z2_2 = R02 * d_0 + R12 * d_1 + R22 * d_2

                r2_1 = z1_0 * z1_0 + z1_1 * z1_1 + z1_2 * z1_2
                r2_2 = z2_0 * z2_0 + z2_1 * z2_1 + z2_2 * z2_2
                r1p = [D(1)] * 7
                r2p = [D(1)] * 7
                for k in range(1, 7):
                    r1p[k] = r1p[k - 1] * r2_1
                    r2p[k] = r2p[k - 1] * r2_2

                # Projections p1[a] = m_a . z1, p2[a] = m_a . z2, and their powers 0..12
                p1 = [m6_0[a] * z1_0 + m6_1[a] * z1_1 + m6_2[a] * z1_2 for a in range(6)]
                p2 = [m6_0[a] * z2_0 + m6_1[a] * z2_1 + m6_2[a] * z2_2 for a in range(6)]
                p1_pow = [[D(1)] * 6]
                p2_pow = [[D(1)] * 6]
                for k in range(1, 13):
                    prev1 = p1_pow[-1]; prev2 = p2_pow[-1]
                    p1_pow.append([prev1[a] * p1[a] for a in range(6)])
                    p2_pow.append([prev2[a] * p2[a] for a in range(6)])
                s1_pow = [sum(p1_pow[k]) for k in range(13)]
                s2_pow = [sum(p2_pow[k]) for k in range(13)]

                node_val = D(0)

                # Block S0
                a1 = [r1p[a] if m == 0 else r1p[a] * s1_pow[m] for a, m in sp_s0]
                a2 = [r2p[a] if m == 0 else r2p[a] * s2_pow[m] for a, m in sp_s0]
                for i in range(n0):
                    ai = a1[i]
                    wi = W_S0[i]
                    acc = D(0)
                    for j in range(n0):
                        acc += wi[j] * a2[j]
                    node_val += ai * acc

                # Block S1
                v1_0 = [D(0)] * n1; v1_1 = [D(0)] * n1; v1_2 = [D(0)] * n1
                v2_0 = [D(0)] * n1; v2_1 = [D(0)] * n1; v2_2 = [D(0)] * n1
                for idx, (typ, a, m) in enumerate(sp_s1):
                    r1a = r1p[a]; r2a = r2p[a]
                    if typ == "g":
                        pm1 = p1_pow[m]; pm2 = p2_pow[m]
                        v1_0[idx] = r1a * sum(pm1[c] * m6_0[c] for c in range(6))
                        v1_1[idx] = r1a * sum(pm1[c] * m6_1[c] for c in range(6))
                        v1_2[idx] = r1a * sum(pm1[c] * m6_2[c] for c in range(6))
                        l0 = r2a * sum(pm2[c] * m6_0[c] for c in range(6))
                        l1 = r2a * sum(pm2[c] * m6_1[c] for c in range(6))
                        l2 = r2a * sum(pm2[c] * m6_2[c] for c in range(6))
                    else:
                        sc1 = r1a * s1_pow[m]; sc2 = r2a * s2_pow[m]
                        v1_0[idx] = sc1 * z1_0; v1_1[idx] = sc1 * z1_1; v1_2[idx] = sc1 * z1_2
                        l0 = sc2 * z2_0; l1 = sc2 * z2_1; l2 = sc2 * z2_2
                    v2_0[idx] = R00 * l0 + R01 * l1 + R02 * l2
                    v2_1[idx] = R10 * l0 + R11 * l1 + R12 * l2
                    v2_2[idx] = R20 * l0 + R21 * l1 + R22 * l2
                for i in range(n1):
                    wi = W_S1[i]
                    acc0 = acc1 = acc2 = D(0)
                    for j in range(n1):
                        wij = wi[j]
                        acc0 += wij * v2_0[j]; acc1 += wij * v2_1[j]; acc2 += wij * v2_2[j]
                    node_val += v1_0[i] * acc0 + v1_1[i] * acc1 + v1_2[i] * acc2

                # Higher spins S5, S6, S10, S12:
                # For each block, let U[i][a] = r1p[a_i]*p1_pow[k_i][a], V[j][b] = r2p[a_j]*p2_pow[k_j][b]
                # Contribution = sum_{a,b} K[a][b] * (sum_{i,j} W_{ij} U[i][a] V[j][b])
                # Even faster: group by unique k_pow! Wait: each block has at most 4 unique k_pows!
                for bname, ell, sp_b in spin_specs:
                    Wb = W_sp[bname]
                    K = K_mats[ell]
                    nb = len(sp_b)
                    # Compute T_b[j][a] = sum_b' K[a][b'] * V[j][b']
                    U_mat = [[r1p[ap] * p1_pow[kp][a] for a in range(6)] for ap, kp in sp_b]
                    V_mat = [[r2p[ap] * p2_pow[kp][b] for b in range(6)] for ap, kp in sp_b]
                    # Compute KV[j][a] = sum_b K[a][b] * V[j][b]
                    KV = [[sum(K[a][b] * V_mat[j][b] for b in range(6)) for a in range(6)] for j in range(nb)]
                    for i in range(nb):
                        wi = Wb[i]
                        ui = U_mat[i]
                        for a in range(6):
                            acc = D(0)
                            for j in range(nb):
                                acc += wi[j] * KV[j][a]
                            node_val += ui[a] * acc

                total_P += w3 * node_val

    return total_P


def eval_lambda_quadrature_D(cert, W_S0, gh_nodes, gh_weights):
    s2 = D(2).sqrt()
    n = len(gh_nodes)
    sp_s0 = cert["blocks_spec"]["S0"]
    n0 = len(sp_s0)
    v0 = [D(0)] * n0
    m6_0 = [M6_D[a][0] for a in range(6)]
    m6_1 = [M6_D[a][1] for a in range(6)]
    m6_2 = [M6_D[a][2] for a in range(6)]
    for ix in range(n):
        z0 = s2 * gh_nodes[ix]; wx = gh_weights[ix]
        for iy in range(n):
            z1 = s2 * gh_nodes[iy]; wxy = wx * gh_weights[iy]
            for iz in range(n):
                z2 = s2 * gh_nodes[iz]; w3 = wxy * gh_weights[iz]
                r2 = z0 * z0 + z1 * z1 + z2 * z2
                rp = [D(1)] * 7
                for k in range(1, 7):
                    rp[k] = rp[k - 1] * r2
                pz = [m6_0[a] * z0 + m6_1[a] * z1 + m6_2[a] * z2 for a in range(6)]
                sp6 = sum(x ** 6 for x in pz)
                sp10 = sum(x ** 10 for x in pz)
                sp12 = sum(x ** 12 for x in pz)
                sm = {0: D(1), 6: sp6, 10: sp10, 12: sp12}
                for idx, (a, m) in enumerate(sp_s0):
                    v0[idx] += w3 * rp[a] * sm[m]
    lam = D(0)
    for i in range(n0):
        for j in range(n0):
            lam += v0[i] * W_S0[i][j] * v0[j]
    return lam


def axis_angle_D(ax, deg):
    nrm = (to_D(ax[0]) ** 2 + to_D(ax[1]) ** 2 + to_D(ax[2]) ** 2).sqrt()
    ux, uy, uz = to_D(ax[0]) / nrm, to_D(ax[1]) / nrm, to_D(ax[2]) / nrm
    th = mpmath.mpf(str(deg)) * mpmath.pi / 180
    c = D(mpmath.nstr(mpmath.cos(th), 45))
    s = D(mpmath.nstr(mpmath.sin(th), 45))
    omc = D(1) - c
    return [
        [c + ux * ux * omc, ux * uy * omc - uz * s, ux * uz * omc + uy * s],
        [uy * ux * omc + uz * s, c + uy * uy * omc, uy * uz * omc - ux * s],
        [uz * ux * omc - uy * s, uz * uy * omc + ux * s, c + uz * uz * omc],
    ]


def cayley_D(t1, t2, t3):
    t1, t2, t3 = to_D(t1), to_D(t2), to_D(t3)
    d = D(1) + t1 * t1 + t2 * t2 + t3 * t3
    return [
        [(D(1) + t1 * t1 - t2 * t2 - t3 * t3) / d, D(2) * (t1 * t2 - t3) / d, D(2) * (t1 * t3 + t2) / d],
        [D(2) * (t1 * t2 + t3) / d, (D(1) - t1 * t1 + t2 * t2 - t3 * t3) / d, D(2) * (t2 * t3 - t1) / d],
        [D(2) * (t1 * t3 - t2) / d, D(2) * (t2 * t3 + t1) / d, (D(1) - t1 * t1 - t2 * t2 + t3 * t3) / d],
    ]


def unit_D(v):
    vd = [to_D(x) for x in v]
    nrm = (vd[0] ** 2 + vd[1] ** 2 + vd[2] ** 2).sqrt()
    return [x / nrm for x in vd]


def main():
    base = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) >= 2 else os.path.join(base, "cert_102c_m12_60grp_sealed_v4.json")
    syz_path = sys.argv[2] if len(sys.argv) >= 3 else os.path.join(base, "syzygy_60_m12_exact.json")
    cert = json.load(open(cert_path))
    syz = json.load(open(syz_path))

    # 1) Exact-Q Machin pi^3 + dodecahedron volume check
    pi_lo, pi_hi = derive_exact_pi_bounds()
    pi32_lo_Q = F(cert["pi32_lo_Q"])
    V_hi_Q = F(cert["V_hi_Q"])
    check(pi32_lo_Q ** 2 < pi_lo ** 3, "pi32_lo_Q^2 not below Machin pi_lo^3")
    lhs_v = 13000 - V_hi_Q * V_hi_Q
    check(V_hi_Q > 0 and V_hi_Q * V_hi_Q < 13000 and lhs_v * lhs_v <= 5 * (5800 ** 2), "V_hi_Q not >= Vol(D)")
    vol_D = (D(13000) - D(5800) * S5_D).sqrt()
    pi_D = D(mpmath.nstr(mpmath.pi, 45))
    print(f"[PASS 1/3] Exact-Q Machin pi^3 & Vol(D) enclosures verified:")
    print(f"           Vol(D) = {float(vol_D):.15f} <= V_hi_Q = {float(V_hi_Q):.15f}")
    print(f"           pi_lo^3 = {float(pi_lo**3):.15f} > pi32_lo_Q^2 = {float(pi32_lo_Q**2):.15f}")

    # Precompute W_D in 45-digit Decimal
    DEN_D = D(cert["DEN"])
    W_D = {b: [[D(x) / DEN_D for x in row] for row in mat] for b, mat in cert["W_int"].items()}
    gh_x, gh_w = gauss_hermite_highprec(15)

    # 2) Independent 15^3 45-digit Gauss-Hermite normalization cross-check
    I3 = [[D(1), D(0), D(0)], [D(0), D(1), D(0)], [D(0), D(0), D(1)]]
    f0_quad = eval_gram_quadrature_D(cert, W_D, [D(0), D(0), D(0)], I3, gh_x, gh_w)
    lam_quad = eval_lambda_quadrature_D(cert, W_D["S0"], gh_x, gh_w)
    sa_D = to_D(F(cert["sa"]))
    bound_quad_exact = vol_D * (sa_D ** 3) * f0_quad / ((pi_D ** 3).sqrt() * lam_quad)
    bound_quad_cert_consts = to_D(V_hi_Q) * (sa_D ** 3) * f0_quad / (to_D(pi32_lo_Q) * lam_quad)
    bound_cert = to_D(F(cert["eff_hi_Q"]))
    rel_bnd = abs(bound_quad_cert_consts - bound_cert) / abs(bound_cert)
    print(f"[PASS 2/3] Independent 15^3 45-digit Gauss-Hermite Cohn-Elkies normalization cross-check:")
    print(f"           f0_quad  = {float(f0_quad):.15e}  lam_quad = {float(lam_quad):.15e}")
    print(f"           bound(cert consts) = {float(bound_quad_cert_consts):.15f} vs cert {float(bound_cert):.15f} (rel err {float(rel_bnd):.2e})")
    print(f"           bound(exact Vol/pi)= {float(bound_quad_exact):.15f}")
    check(rel_bnd < D("1e-25"), f"Normalization bound mismatch: rel={rel_bnd}")

    # 3) Pointwise comparison across 12 critical + generic SO(3) poses!
    poses = [
        ("Origin (0, I)", [0, 0, 1], I3, D(0)),
        ("Face-face R=I (r=2.0)", [-x for x in M6_D[0]], I3, D("2.0")),
        ("Face-face twisted 18 deg (r=2.0)", [-x for x in M6_D[0]], axis_angle_D([-x for x in M6_D[0]], "18"), D("2.0")),
        ("Vertex-vertex R=I (r=2.52)", [1, 1, 1], I3, D("2.52")),
        ("Edge-edge R=I (r=2.30)", [0, 0, 1], I3, D("2.30")),
        ("Worst EE contact (r=2.36775)", ["0.36524196633657852", "-0.16017375125078656", "-0.91702926640148241"],
         axis_angle_D(["-0.19697833", "0.56877492", "0.79855784"], "165.4833"), D("2.3677492669904177")),
        ("Collar near-boundary (r=2.039)", ["0.1", "0.2", "1.0"], cayley_D("0.15", "-0.12", "0.08"), D("2.039")),
        ("Mid bulk (r=3.15)", ["0.3", "0.1", "1.0"], cayley_D("-0.22", "0.18", "-0.14"), D("3.15")),
        ("Outer bulk (r=5.20)", ["0.15", "0.45", "1.0"], cayley_D("0.28", "-0.09", "0.19"), D("5.20")),
        ("Tail seam (r=8.00)", ["0.2", "0.35", "1.0"], cayley_D("-0.1", "0.3", "-0.2"), D("8.00")),
        ("Generic SO(3) pose 1 (r=2.45)", ["-0.4", "0.7", "0.5"], cayley_D("0.35", "0.21", "-0.17"), D("2.45")),
        ("Generic SO(3) pose 2 (r=4.10)", ["0.6", "-0.5", "0.6"], cayley_D("-0.29", "-0.15", "0.31"), D("4.10")),
    ]
    max_rel = D(0)
    for name, u_raw, R, r in poses:
        u = unit_D(u_raw)
        x_vec = [r * u[c] for c in range(3)]
        p_quad = eval_gram_quadrature_D(cert, W_D, x_vec, R, gh_x, gh_w)
        p_105, p_60 = eval_cert_poly_105_and_60_D(cert, syz, u, R, r)
        denom = max(D(1), abs(p_105))
        rel_105 = abs(p_quad - p_105) / denom
        rel_60 = abs(p_quad - p_60) / denom
        max_rel = max(max_rel, rel_105, rel_60)
        print(f"           {name:34s}: P_quad={float(p_quad):+.10e}  rel105={float(rel_105):.2e}  rel60={float(rel_60):.2e}")
        check(rel_105 < D("1e-20") and rel_60 < D("1e-20"), f"Quadrature mismatch at {name}: rel105={rel_105}, rel60={rel_60}")
    print(f"[PASS 3/3] Independent 15^3 45-digit Gauss-Hermite cross-check PASS on all {len(poses)}/{len(poses)} poses (max rel err = {float(max_rel):.2e} < 1e-20)!")


if __name__ == "__main__":
    main()
