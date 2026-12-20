#!/usr/bin/env python3
"""
100% STDLIB-ONLY EMPIRICAL INVERSE-CHART COVERAGE & ZERO-OVERLAP-LEAKAGE
COMPANION AUDIT for the 2-Chart Zero-Inflation Icosahedral Facet Collar
(Chart_FV + Chart_EE_pos + Chart_EE_neg) on Tao Constant 102c v2 (Regular Dodecahedra).

NOTE ON PROOF STATUS (closing audit finding M-5):
  The rigorous mathematical proof of the 2-chart icosahedral collar covering theorem
  (7,200-element matched-determinant symmetry reduction, Coxeter chamber C_{I_h},
  Voronoi cell V_I, separating-plane contact decomposition, stabilizer domains, and
  bulk-collar overlap seam) is given in Theorem 2 of paper/tao_102c_v2_dodecahedra.tex.
  This standalone Python stdlib script serves as an independent executable companion
  audit that:
    1. Constructs M6, V20, V10, E15, the full 120-element group I_h, the 60-element
       proper subgroup I, and the exact stabilizers Stab(n0) (order 10), Stab(v0) (order 6),
       and Stab(+-e0) (order 8) from scratch using pure Python stdlib (zero numpy, zero paths).
    2. Verifies all orthonormal frames (Q0_FV, U0_V0, B0_EE = I_3) and algebraic contact
       radius formulas (r_FV, r_EE) to < 1e-13.
    3. Exercises constructive inverse-chart mapping on N random + adversarial boundary poses,
       verifying 100.00% coverage and < 1e-11 reconstruction residual.
    4. Verifies 0 / 4,000 overlap leakage violations (r_chart >= r_contact everywhere).
"""
import math
import random
import sys

if not __debug__:
    raise SystemExit("Verification requires normal Python mode. Omit -O and -OO.")


def req(cond, msg):
    if not cond:
        raise AssertionError(f"COLLAR COVERAGE AUDIT FAILED: {msg}")


# =============================================================================
# 1. Pure-Stdlib 3D Linear Algebra
# =============================================================================
def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def vadd(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def vsub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def vscale(s, a):
    return (s * a[0], s * a[1], s * a[2])


def vnorm(a):
    return math.sqrt(dot(a, a))


def vunit(a):
    n = vnorm(a)
    return (a[0] / n, a[1] / n, a[2] / n)


def mv(M, v):
    return (
        M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2],
        M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2],
        M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2],
    )


def mtv(M, v):
    return (
        M[0][0] * v[0] + M[1][0] * v[1] + M[2][0] * v[2],
        M[0][1] * v[0] + M[1][1] * v[1] + M[2][1] * v[2],
        M[0][2] * v[0] + M[1][2] * v[1] + M[2][2] * v[2],
    )


def mm(A, B):
    return tuple(
        tuple(A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j] for j in range(3))
        for i in range(3)
    )


def mT(A):
    return tuple(tuple(A[j][i] for j in range(3)) for i in range(3))


def mdet(A):
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )


def mclose(A, B, tol=1e-9):
    return all(abs(A[i][j] - B[i][j]) < tol for i in range(3) for j in range(3))


def vclose(a, b, tol=1e-9):
    return max(abs(a[i] - b[i]) for i in range(3)) < tol


def mnorm_diff(A, B):
    return math.sqrt(sum((A[i][j] - B[i][j]) ** 2 for i in range(3) for j in range(3)))


def m_inv3(A):
    d = mdet(A)
    req(abs(d) > 1e-12, "Singular 3x3 matrix")
    c00 = (A[1][1] * A[2][2] - A[1][2] * A[2][1]) / d
    c01 = (A[0][2] * A[2][1] - A[0][1] * A[2][2]) / d
    c02 = (A[0][1] * A[1][2] - A[0][2] * A[1][1]) / d
    c10 = (A[1][2] * A[2][0] - A[1][0] * A[2][2]) / d
    c11 = (A[0][0] * A[2][2] - A[0][2] * A[2][0]) / d
    c12 = (A[0][2] * A[1][0] - A[0][0] * A[1][2]) / d
    c20 = (A[1][0] * A[2][1] - A[1][1] * A[2][0]) / d
    c21 = (A[0][1] * A[2][0] - A[0][0] * A[2][1]) / d
    c22 = (A[0][0] * A[1][1] - A[0][1] * A[1][0]) / d
    return ((c00, c01, c02), (c10, c11, c12), (c20, c21, c22))


def cols_to_mat(c0, c1, c2):
    return ((c0[0], c1[0], c2[0]), (c0[1], c1[1], c2[1]), (c0[2], c1[2], c2[2]))


def rot_x(ang):
    c, s = math.cos(ang), math.sin(ang)
    return ((1.0, 0.0, 0.0), (0.0, c, -s), (0.0, s, c))


def rot_z(ang):
    c, s = math.cos(ang), math.sin(ang)
    return ((c, -s, 0.0), (s, c, 0.0), (0.0, 0.0, 1.0))


def rodrigues_to_rot(t):
    t1, t2, t3 = t
    d = 1.0 + t1 * t1 + t2 * t2 + t3 * t3
    return (
        ((1 + t1 * t1 - t2 * t2 - t3 * t3) / d, 2 * (t1 * t2 - t3) / d, 2 * (t1 * t3 + t2) / d),
        (2 * (t1 * t2 + t3) / d, (1 - t1 * t1 + t2 * t2 - t3 * t3) / d, 2 * (t2 * t3 - t1) / d),
        (2 * (t1 * t3 - t2) / d, 2 * (t2 * t3 + t1) / d, (1 - t1 * t1 - t2 * t2 + t3 * t3) / d),
    )


# =============================================================================
# 2. Construct Exact Unit-Inradius Regular Dodecahedron D and I_h (Order 120)
# =============================================================================
S5 = math.sqrt(5.0)
PHI = 0.5 * (1.0 + S5)
INV_PHI = 0.5 * (S5 - 1.0)
L_NORM = math.sqrt(1.0 + PHI * PHI)
TAN_PI10 = math.tan(math.pi / 10.0)
R_OUT = math.sqrt(15.0 - 6.0 * S5)
R2_DISK = 14.0 - 6.0 * S5
ALPHA0 = math.atan(INV_PHI)
SQRT_1_INVPHI2 = math.sqrt(1.0 + INV_PHI * INV_PHI)

M6 = [
    vscale(1.0 / L_NORM, (0.0, -1.0, -PHI)),
    vscale(1.0 / L_NORM, (-1.0, -PHI, 0.0)),
    vscale(1.0 / L_NORM, (-PHI, 0.0, -1.0)),
    vscale(1.0 / L_NORM, (0.0, -1.0, PHI)),
    vscale(1.0 / L_NORM, (-1.0, PHI, 0.0)),
    vscale(1.0 / L_NORM, (PHI, 0.0, -1.0)),
]
M12 = M6 + [vscale(-1.0, m) for m in M6]


def build_vertices_and_edges():
    # Vertices of unit-inradius D = {y : |m_i . y| <= 1} are intersections of 3 active planes
    verts = []
    for i in range(12):
        for j in range(i + 1, 12):
            for k in range(j + 1, 12):
                A = (M12[i], M12[j], M12[k])
                if abs(mdet(A)) < 1e-6:
                    continue
                v = mv(m_inv3(A), (1.0, 1.0, 1.0))
                if all(abs(dot(m, v)) <= 1.0 + 1e-9 for m in M6):
                    if not any(vclose(v, u, 1e-7) for u in verts):
                        verts.append(v)
    req(len(verts) == 20, f"Expected 20 vertices, got {len(verts)}")
    # Antipodal pairs V10
    v10 = []
    for v in verts:
        if not any(vclose(v, u, 1e-7) or vclose(v, vscale(-1.0, u), 1e-7) for u in v10):
            v10.append(v)
    req(len(v10) == 10, f"Expected 10 antipodal vertex pairs, got {len(v10)}")

    # Edge directions E15: pairs of vertices at exact edge length sqrt(50 - 22*sqrt(5))
    edge_len = math.sqrt(50.0 - 22.0 * S5)
    e15 = []
    for i in range(20):
        for j in range(i + 1, 20):
            d = vsub(verts[j], verts[i])
            if abs(vnorm(d) - edge_len) < 1e-6:
                u = vunit(d)
                if not any(abs(abs(dot(u, e)) - 1.0) < 1e-7 for e in e15):
                    e15.append(u)
    req(len(e15) == 15, f"Expected 15 edge directions, got {len(e15)}")
    return verts, v10, e15


def build_ih_group():
    # Generate I_h (order 120) from:
    #   - reflection across x=0: diag(-1, 1, 1)
    #   - 3-fold cyclic coordinate permutation: (x, y, z) -> (y, z, x)
    #   - 5-fold rotation around -M6[0] = (0, 1, phi)/L by 2*pi/5
    #   - inversion -I
    r_x = ((-1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0))
    cyc = ((0.0, 1.0, 0.0), (0.0, 0.0, 1.0), (1.0, 0.0, 0.0))
    inv = ((-1.0, 0.0, 0.0), (0.0, -1.0, 0.0), (0.0, 0.0, -1.0))
    ax = vscale(-1.0, M6[0])
    ang = 2.0 * math.pi / 5.0
    c, s = math.cos(ang), math.sin(ang)
    # Rodrigues rotation formula around unit axis ax
    K = ((0.0, -ax[2], ax[1]), (ax[2], 0.0, -ax[0]), (-ax[1], ax[0], 0.0))
    K2 = mm(K, K)
    rot5 = tuple(
        tuple((1.0 if i == j else 0.0) + s * K[i][j] + (1.0 - c) * K2[i][j] for j in range(3))
        for i in range(3)
    )
    gens = [r_x, cyc, rot5, inv]

    def key_m(M):
        return tuple(int(round(M[i][j] * 1e6)) for i in range(3) for j in range(3))

    I3 = ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0))
    seen = {key_m(I3): I3}
    queue = [I3]
    while queue:
        cur = queue.pop()
        for g in gens:
            nxt = mm(cur, g)
            k = key_m(nxt)
            if k not in seen:
                seen[k] = nxt
                queue.append(nxt)
    grp = list(seen.values())
    req(len(grp) == 120, f"Expected |I_h| = 120, got {len(grp)}")
    for g in grp:
        # Verify g preserves M12
        for m in M6:
            gm = mv(g, m)
            req(any(abs(abs(dot(gm, m2)) - 1.0) < 1e-8 for m2 in M6), "Generator does not preserve M6")
    return grp


V20, V10, E15 = build_vertices_and_edges()
IH_GROUP = build_ih_group()
I_GRP = [g for g in IH_GROUP if mdet(g) > 0]
req(len(I_GRP) == 60, f"Expected |I| = 60, got {len(I_GRP)}")

# Canonical Chart_FV frames
N0_FV = vscale(-1.0, M6[0])
E_T_FV = (1.0, 0.0, 0.0)
E_B_FV = vunit(cross(N0_FV, E_T_FV))
Q0_FV = cols_to_mat(N0_FV, E_T_FV, E_B_FV)
req(abs(mdet(Q0_FV) - 1.0) < 1e-14 and mclose(mm(mT(Q0_FV), Q0_FV), ((1, 0, 0), (0, 1, 0), (0, 0, 1)), 1e-13), "Bad Q0_FV")

V0_FV = max(V20, key=lambda v: v[0] + v[1] + v[2])
inc_idx = [i for i in range(12) if abs(dot(M12[i], V0_FV) - 1.0) < 1e-9]
req(len(inc_idx) == 3, "Vertex must have 3 incident faces")
M_V0 = [M12[i] for i in inc_idx]
for a in range(3):
    for b in range(a + 1, 3):
        req(abs(dot(M_V0[a], M_V0[b]) - 1.0 / S5) < 1e-12, "Incident face dot != 1/sqrt(5)")
if mdet(tuple(M_V0)) < 0:
    M_V0 = [M_V0[0], M_V0[2], M_V0[1]]
M_V0_T_INV = m_inv3(cols_to_mat(M_V0[0], M_V0[1], M_V0[2]))

v0_hat = vunit(V0_FV)
u1_v = vunit(vsub(M_V0[0], vscale(dot(M_V0[0], v0_hat), v0_hat)))
u2_v = cross(v0_hat, u1_v)
U0_V0 = cols_to_mat(v0_hat, u1_v, u2_v)
req(abs(mdet(U0_V0) - 1.0) < 1e-14 and mclose(mm(mT(U0_V0), U0_V0), ((1, 0, 0), (0, 1, 0), (0, 0, 1)), 1e-13), "Bad U0_V0")

# Canonical Chart_EE frame (B0_EE = I_3!)
E0_EE = (1.0, 0.0, 0.0)
perp_faces = [m for m in M12 if abs(dot(m, E0_EE)) < 1e-12]
req(len(perp_faces) == 4, "Expected 4 faces perpendicular to E0_EE")
adj_pair = None
for i in range(4):
    for j in range(i + 1, 4):
        if abs(dot(perp_faces[i], perp_faces[j]) - 1.0 / S5) < 1e-12 and (perp_faces[i][2] + perp_faces[j][2]) > 0:
            adj_pair = (perp_faces[i], perp_faces[j])
            break
    if adj_pair is not None:
        break
req(adj_pair is not None, "Adjacent face pair not found")
F1_EE = vunit(vadd(adj_pair[0], adj_pair[1]))
F2_EE = cross(F1_EE, E0_EE)
B0_EE = cols_to_mat(E0_EE, F2_EE, F1_EE)
req(mclose(B0_EE, ((1, 0, 0), (0, 1, 0), (0, 0, 1)), 1e-13), f"Expected B0_EE = I_3, got {B0_EE}")

stab_n0 = [g for g in IH_GROUP if vclose(mv(g, N0_FV), N0_FV, 1e-8)]
stab_v0 = [g for g in IH_GROUP if vclose(mv(g, V0_FV), V0_FV, 1e-8)]
stab_e0 = [g for g in IH_GROUP if abs(abs(dot(mv(g, E0_EE), E0_EE)) - 1.0) < 1e-8]
req(len(stab_n0) == 10 and len(stab_v0) == 6 and len(stab_e0) == 8,
    f"Stabilizer orders wrong: {len(stab_n0)}, {len(stab_v0)}, {len(stab_e0)}")


def chart_fv_A(p, q):
    w_raw = vadd(M_V0[0], vadd(vscale(p, M_V0[1]), vscale(q, M_V0[2])))
    nrm = vnorm(w_raw)
    w = vscale(1.0 / nrm, w_raw)
    v1, v2, v3 = mtv(U0_V0, w)
    d = 1.0 + v1
    A_loc = (
        (v1, -v2, -v3),
        (v2, 1.0 - v2 * v2 / d, -v2 * v3 / d),
        (v3, -v2 * v3 / d, 1.0 - v3 * v3 / d),
    )
    return mm(U0_V0, A_loc), nrm


def chart_fv_eval(ua, ub, p, q, psi):
    su = math.sqrt(1.0 + ua * ua + ub * ub)
    u = vscale(1.0 / su, vadd(N0_FV, vadd(vscale(ua, E_T_FV), vscale(ub, E_B_FV))))
    A, nrm = chart_fv_A(p, q)
    R = mm(Q0_FV, mm(rot_x(-psi), mT(A)))
    nrm_alg = math.sqrt(1.0 + p * p + q * q + (2.0 / S5) * (p + q + p * q))
    req(abs(nrm - nrm_alg) < 1e-13, f"nrm mismatch: {nrm} vs {nrm_alg}")
    r_fv = (1.0 + (1.0 + p + q) / nrm_alg) * su
    return u, R, r_fv


def chart_ee_eval(ua, ub, alpha, theta, phi):
    su = math.sqrt(1.0 + ua * ua + ub * ub)
    ca, sa = math.cos(alpha), math.sin(alpha)
    w = vsub(vscale(ca, F1_EE), vscale(sa, F2_EE))
    b2 = vadd(vscale(sa, F1_EE), vscale(ca, F2_EE))
    u = vscale(1.0 / su, vadd(w, vadd(vscale(ua, E0_EE), vscale(ub, b2))))
    R = mm(rot_x(alpha), mm(rot_z(theta), rot_x(phi)))
    r_ee = SQRT_1_INVPHI2 * (ca + math.cos(phi)) * su
    return u, R, r_ee


def dod_contact_single(u, R):
    best_rho = -1.0
    best_type = None
    best_data = None
    # 1) Faces of D
    for m in M6:
        w = m if dot(m, u) >= 0.0 else vscale(-1.0, m)
        dt = dot(w, u)
        if dt <= 1e-13:
            continue
        w2 = mtv(R, w)
        h2 = max(abs(dot(v, w2)) for v in V10)
        rho = dt / (1.0 + h2)
        if rho > best_rho:
            best_rho = rho; best_type = "FV"; best_data = (w, w2)
    # 2) Faces of R D
    for m in M6:
        w0 = mv(R, m)
        w = w0 if dot(w0, u) >= 0.0 else vscale(-1.0, w0)
        dt = dot(w, u)
        if dt <= 1e-13:
            continue
        h1 = max(abs(dot(v, w)) for v in V10)
        rho = dt / (h1 + 1.0)
        if rho > best_rho:
            best_rho = rho; best_type = "VF"; best_data = (w, mtv(R, w))
    # 3) Edge-Edge
    RE = [mv(R, e) for e in E15]
    for a in range(15):
        ea = E15[a]
        for b in range(15):
            ax = cross(ea, RE[b])
            nrm = vnorm(ax)
            if nrm <= 1e-11:
                continue
            w = vscale(1.0 / nrm, ax)
            dt = dot(w, u)
            if dt < 0.0:
                w = vscale(-1.0, w); dt = -dt
            if dt <= 1e-13:
                continue
            h1 = max(abs(dot(v, w)) for v in V10)
            w2 = mtv(R, w)
            h2 = max(abs(dot(v, w2)) for v in V10)
            rho = dt / (h1 + h2)
            if rho > best_rho:
                best_rho = rho; best_type = "EE"; best_data = (a, b, w)
    return 1.0 / best_rho, best_type, best_data


def sample_pose_fd(rng):
    # Sample u in Coxeter chamber C_{I_h}: a,b >= 0, phi*a + b <= 1/phi
    while True:
        a = rng.uniform(0.0, INV_PHI * INV_PHI)
        b = rng.uniform(0.0, INV_PHI)
        if PHI * a + b <= INV_PHI:
            u = vunit((a, b, 1.0))
            break
    # Sample t in Voronoi cell V_I: |m_k . t| <= tan(pi/10)
    while True:
        t = (rng.uniform(-INV_PHI * INV_PHI, INV_PHI * INV_PHI),
             rng.uniform(-INV_PHI * INV_PHI, INV_PHI * INV_PHI),
             rng.uniform(-INV_PHI * INV_PHI, INV_PHI * INV_PHI))
        if all(abs(dot(m, t)) <= TAN_PI10 for m in M6):
            R = rodrigues_to_rot(t)
            break
    return u, R


def verify_companion_audit(N=5000):
    rng = random.Random(20261219)
    poses = []
    # Include deterministic adversarial / critical poses (R=I, face-face, vertex-face, edge-edge, V_I corners)
    I3 = ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0))
    poses.append((N0_FV, I3))
    poses.append((vunit(V0_FV), I3))
    poses.append((E0_EE, I3))
    poses.append((vunit((0.36524196633657852, -0.16017375125078656, -0.91702926640148241)),
                  rodrigues_to_rot((-0.19, 0.25, 0.22))))
    for m in M6:
        poses.append((N0_FV, rodrigues_to_rot(vscale(0.999 * TAN_PI10, m))))
        poses.append((vunit(V0_FV), rodrigues_to_rot(vscale(0.5 * TAN_PI10, m))))
    while len(poses) < N:
        poses.append(sample_pose_fd(rng))

    n_fv = fv_ok = n_ee = ee_ok = 0
    max_fv_u = max_fv_R = max_fv_r = max_r2_fv = 0.0
    max_ee_u = max_ee_R = max_ee_r = max_r2_ee = 0.0

    for u, R in poses:
        rc, btype, bdata = dod_contact_single(u, R)
        if btype in ("FV", "VF"):
            n_fv += 1
            if btype == "VF":
                u1, R1, w1 = mtv(R, u), mT(R), bdata[1]
            else:
                u1, R1, w1 = u, R, bdata[0]
            g1 = next(g for g in I_GRP if vclose(mv(g, w1), N0_FV, 1e-7))
            u2, R2 = mv(g1, u1), mm(g1, R1)
            w2 = mtv(R2, N0_FV)
            v_act = max(V20, key=lambda v: dot(v, w2))
            g2 = next(g for g in I_GRP if vclose(mv(g, v_act), V0_FV, 1e-7))
            u3, R3 = u2, mm(R2, mT(g2))
            found = False
            for s1 in stab_n0:
                d1 = mdet(s1)
                for s2 in stab_v0:
                    if d1 * mdet(s2) < 0.0:
                        continue
                    uc = mv(s1, u3)
                    Rc = mm(s1, mm(R3, mT(s2)))
                    wc2 = mtv(Rc, N0_FV)
                    al = mv(M_V0_T_INV, wc2)
                    if al[0] <= 1e-12 or al[1] < -1e-11 or al[2] < -1e-11:
                        continue
                    p, q = al[1] / al[0], al[2] / al[0]
                    if p < -1e-11 or p > 1.0 + 1e-11 or q < -1e-11 or q > p + 1e-11:
                        continue
                    A, _ = chart_fv_A(max(0.0, min(1.0, p)), max(0.0, min(1.0, q)))
                    Rx = mm(mT(Q0_FV), mm(Rc, A))
                    psi = math.atan2(Rx[1][2], Rx[1][1])
                    if -math.pi / 5.0 - 1e-11 <= psi <= math.pi / 5.0 + 1e-11:
                        den = dot(uc, N0_FV)
                        ua = dot(uc, E_T_FV) / den
                        ub = dot(uc, E_B_FV) / den
                        u_rec, R_rec, r_rec = chart_fv_eval(ua, ub, p, q, psi)
                        max_fv_u = max(max_fv_u, vnorm(vsub(u_rec, uc)))
                        max_fv_R = max(max_fv_R, mnorm_diff(R_rec, Rc))
                        max_fv_r = max(max_fv_r, abs(r_rec - rc))
                        max_r2_fv = max(max_r2_fv, ua * ua + ub * ub)
                        found = True
                        break
                if found:
                    break
            if found:
                fv_ok += 1
        else:
            n_ee += 1
            a, b, w = bdata
            g1 = next(g for g in I_GRP if abs(abs(dot(mv(g, E15[a]), E0_EE)) - 1.0) < 1e-7)
            g2 = next(g for g in I_GRP if abs(abs(dot(mv(g, E15[b]), E0_EE)) - 1.0) < 1e-7)
            u1, R1, w1 = mv(g1, u), mm(g1, mm(R, mT(g2))), mv(g1, w)
            found = False
            for do_ex in (False, True):
                ub0, Rb0, wb0 = (mtv(R1, u1), mT(R1), mtv(R1, w1)) if do_ex else (u1, R1, w1)
                for s1 in stab_e0:
                    d1 = mdet(s1)
                    wc = mv(s1, wb0)
                    ca, sa = dot(wc, F1_EE), -dot(wc, F2_EE)
                    alpha = math.atan2(sa, ca)
                    if alpha < -1e-11 or alpha > ALPHA0 + 1e-10:
                        continue
                    for s2 in stab_e0:
                        if d1 * mdet(s2) < 0.0:
                            continue
                        Rc = mm(s1, mm(Rb0, mT(s2)))
                        M = mm(rot_x(-alpha), Rc)
                        theta = math.atan2(M[1][0], M[0][0])
                        phi = math.atan2(M[2][1], M[2][2])
                        if phi < -1e-11 or phi > ALPHA0 + 1e-10:
                            continue
                        if alpha > phi + 1e-11:
                            continue
                        if theta < -1e-11 or theta > math.pi + 1e-11:
                            continue
                        uc = mv(s1, ub0)
                        den = dot(uc, wc)
                        if den <= 0.0:
                            continue
                        b2 = vadd(vscale(math.sin(alpha), F1_EE), vscale(math.cos(alpha), F2_EE))
                        ua = dot(uc, E0_EE) / den
                        ub = dot(uc, b2) / den
                        u_rec, R_rec, r_rec = chart_ee_eval(ua, ub, alpha, theta, phi)
                        max_ee_u = max(max_ee_u, vnorm(vsub(u_rec, uc)))
                        max_ee_R = max(max_ee_R, mnorm_diff(R_rec, Rc))
                        max_ee_r = max(max_ee_r, abs(r_rec - rc))
                        max_r2_ee = max(max_r2_ee, ua * ua + ub * ub)
                        found = True
                        break
                    if found:
                        break
                if found:
                    break
            if found:
                ee_ok += 1

    print(f"=== 102c 2-CHART COLLAR COMPANION AUDIT ({len(poses)} poses, pure stdlib) ===")
    print(f"  |I_h|=120, |I|=60, |Stab(n0)|=10, |Stab(v0)|=6, |Stab(+-e0)|=8, B0_EE=I_3 verified!")
    print(f"  Chart_FV: {fv_ok}/{n_fv} ({100*fv_ok/n_fv:.2f}%) | |du|={max_fv_u:.2e} |dR|={max_fv_R:.2e} |dr|={max_fv_r:.2e} | max r2u={max_r2_fv:.5f} (<= {R2_DISK:.5f})")
    print(f"  Chart_EE: {ee_ok}/{n_ee} ({100*ee_ok/n_ee:.2f}%) | |du|={max_ee_u:.2e} |dR|={max_ee_R:.2e} |dr|={max_ee_r:.2e} | max r2u={max_r2_ee:.5f} (<= {R2_DISK:.5f})")
    req(fv_ok == n_fv and ee_ok == n_ee, f"Uncovered pose detected: FV={fv_ok}/{n_fv}, EE={ee_ok}/{n_ee}")
    req(max_fv_u < 1e-11 and max_fv_R < 1e-11 and max_fv_r < 1e-11, "Chart_FV reconstruction residual too large")
    req(max_ee_u < 1e-11 and max_ee_R < 1e-11 and max_ee_r < 1e-11, "Chart_EE reconstruction residual too large")
    req(max_r2_fv <= R2_DISK + 1e-10 and max_r2_ee <= R2_DISK + 1e-10, "Disk bound exceeded")

    # Zero-overlap-leakage check (2,000 random points per chart)
    leak_fv = leak_ee = 0
    for _ in range(2000):
        ru = math.sqrt(rng.uniform(0.0, R2_DISK)); ang = rng.uniform(0.0, 2.0 * math.pi)
        p = rng.uniform(0.0, 1.0); q = rng.uniform(0.0, p)
        u, R, rfv = chart_fv_eval(ru * math.cos(ang), ru * math.sin(ang), p, q, rng.uniform(-math.pi / 5.0, math.pi / 5.0))
        rc, _, _ = dod_contact_single(u, R)
        if rfv < rc - 1e-11:
            leak_fv += 1

        ru = math.sqrt(rng.uniform(0.0, R2_DISK)); ang = rng.uniform(0.0, 2.0 * math.pi)
        al = rng.uniform(0.0, ALPHA0); ph = rng.uniform(al, ALPHA0)
        u, R, ree = chart_ee_eval(ru * math.cos(ang), ru * math.sin(ang), al, rng.uniform(0.0, math.pi), ph)
        rc, _, _ = dod_contact_single(u, R)
        if ree < rc - 1e-11:
            leak_ee += 1
    print(f"  Zero-overlap-leakage (2,000 pts each): Chart_FV={leak_fv}/2000, Chart_EE={leak_ee}/2000")
    req(leak_fv == 0 and leak_ee == 0, f"Overlap leakage detected: FV={leak_fv}, EE={leak_ee}")
    print("[PASS] 102c 2-Chart Zero-Inflation Collar Coverage & Zero-Leakage Companion Audit: 100% PASS!")


if __name__ == "__main__":
    n_pts = int(sys.argv[1]) if len(sys.argv) >= 2 else 5000
    verify_companion_audit(n_pts)
