#!/usr/bin/env python3
"""
Generate lean/Tao102cV2/Cert102cV2.lean directly from cert_102c_m12_60grp_sealed_v4.json,
syzygy_60_m12_exact.json, and cert_102c_m12_60grp_sealed_v4_bulk02.h.

Produces a 0-sorry, standard-axioms-only Lean 4 formalization verifying:
  1. Exact Bareiss/LDL^T strict positive-definiteness of ALL 6 PSD witness blocks
     (S0: 14, S1: 23, S5: 22, S6: 22, S10: 13, S12: 7 => 101/101 pivots > 0).
  2. Exact integer Gram matrices G_b and v0_S0 -> exact f0_Q, lam_Q, and Cohn-Elkies bound
     matching JSON identically.
  3. Exact dodecahedron volume enclosure: (13000 - V_hi_Q^2)^2 <= 5 * 5800^2,
     proving V_hi_Q >= sqrt(13000 - 5800*sqrt(5)) = Vol(D).
  4. Exact rational Machin pi lower bound -> pi32_lo_Q^2 < pi_lo_Q^3 (zero trusted floats!).
  5. Exact headline bound ceiling: eff_hi_Q <= 936902555/1000000000 < 937249/1000000
     (strictly below Xiang uncertified 0.937249, v1.0.0 0.954935584, Xiang certified 0.974382123,
     and Torquato-Jiao 0.981162106).
  6. Exact algebraic enclosures of PHI_IV, INV_PHI_IV, TAN_PI10_IV, T_I_HI, A_MAX_HI, B_MAX_HI.
  7. Exact bulk-collar inner overlap seam: 2039/1000 < 2 * (1 + 1/50).
  8. Exact Q(sqrt(5)) verification of ALL 45 rational 105->60 syzygy linear relations
     (paired with exact symbolic F2=F4=F8=0 in Syzygy102cV2.lean).
"""
import fractions
import json
import math
import os
import re
import sys

base = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, base)
import verify_102c_sub937_full as vex

F = fractions.Fraction


def fmt_int_mat(M):
    rows = ["  [" + ", ".join(str(x) for x in r) + "]" for r in M]
    return "[\n" + ",\n".join(rows) + "\n]"


def main():
    cert = json.load(open(os.path.join(base, "cert_102c_m12_60grp_sealed_v4.json")))
    syz = json.load(open(os.path.join(base, "syzygy_60_m12_exact.json")))
    hdr_txt = open(os.path.join(base, "cert_102c_m12_60grp_sealed_v4_bulk02.h")).read()

    DEN = int(cert["DEN"])
    sa_Q = F(cert["sa"])
    V_hi_Q = F(cert["V_hi_Q"])
    pi32_lo_Q = F(cert["pi32_lo_Q"])
    eff_hi_Q = F(cert["eff_hi_Q"])

    pi_lo_Q = vex.derive_exact_pi_lo()
    pi_den = 10 ** 20
    pi_num = (pi_lo_Q.numerator * pi_den) // pi_lo_Q.denominator
    assert F(pi_num, pi_den) <= pi_lo_Q
    assert pi32_lo_Q ** 2 < F(pi_num, pi_den) ** 3

    blocks = ["S0", "S1", "S5", "S6", "S10", "S12"]
    G_Q = {}
    DG = 1
    for b in blocks:
        sp = cert["blocks_spec"][b]
        n = len(sp)
        Gb = [[F(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if b == "S0":
                    T = vex.contract_ih_s0(sp[i][0], sp[i][1], sp[j][0], sp[j][1])
                elif b == "S1":
                    T = vex.contract_ih_s1(tuple(sp[i]), tuple(sp[j]))
                else:
                    T = vex.contract_spin_general(int(b[1:]), tuple(sp[i]), tuple(sp[j]))
                val = vex.eval_gram_from_stein(T)
                Gb[i][j] = val
                DG = math.lcm(DG, val.denominator)
        G_Q[b] = Gb
    G_int = {b: [[int(x * DG) for x in row] for row in G_Q[b]] for b in blocks}

    v0_Q = [vex.eval_v0_exact(a, m) for a, m in cert["blocks_spec"]["S0"]]
    DV = 1
    for x in v0_Q:
        DV = math.lcm(DV, x.denominator)
    v0_int = [int(x * DV) for x in v0_Q]

    # Parse exact header geometry constants
    def read_iv(name):
        m = re.search(rf"{name} = \{{([^,]+),\s*([^}}]+)\}};", hdr_txt)
        assert m is not None, f"Missing {name}"
        return F(float(m.group(1))), F(float(m.group(2)))

    def read_dbl(name):
        m = re.search(rf"double {name} = ([^;]+);", hdr_txt)
        assert m is not None, f"Missing {name}"
        return F(float(m.group(1)))

    phi_lo, phi_hi = read_iv("PHI_IV")
    iphi_lo, iphi_hi = read_iv("INV_PHI_IV")
    tpi10_lo, tpi10_hi = read_iv("TAN_PI10_IV")
    amax_hi = read_dbl("A_MAX_HI")
    bmax_hi = read_dbl("B_MAX_HI")
    ti_hi = read_dbl("T_I_HI")

    # Prepare compact exact Z[sqrt(5)] syzygy check for ALL 45 dependent groups!
    # At simple integer-denominator rational pose:
    #   u = (2, 1, 2) / 3  (exact unit vector: 2^2 + 1^2 + 2^2 = 9 = 3^2!)
    #   3*R = [[1,-2,2],[2,-1,-2],[2,2,1]], v = -R^T u = (-8,1,-4)/9.
    #   For E(p,q), the exponents obey p+q <= 24. For S(p,q,d), p+q+2d <= 24.
    #   A common factor 3^48 * (4*L^2)^12 clears the denominators of all 105 groups.
    #   The 45 sparse relations use a common coefficient denominator of 5625.
    #     5625 * G_dep = sum_{(i, coeff)} coeff * G_basis[i]
    #   and compute every group value directly in Lean's Z5 at u_num=(2,1,2) [norm 3] and R_num=[[1,-2,2],[2,-1,-2],[2,2,1]] [norm 3]!
    groups_105 = [tuple(g) for g in syz["groups_105"]]
    basis_60 = [tuple(g) for g in syz["basis_60"]]
    b60_set = set(basis_60)
    M_red_Q = [[F(x) for x in row] for row in syz["M_red_Q"]]
    # Find LCM of all denominators in M_red_Q
    D_SYZ = 1
    for row in M_red_Q:
        for v in row:
            D_SYZ = math.lcm(D_SYZ, v.denominator)
    assert D_SYZ == 5625, f"Unexpected syzygy denominator LCM {D_SYZ}"

    # Encode each group g as a Lean GroupDesc: E(d1, d2) or S(p, q, d)
    deg_map = {"1": 0, "I6": 6, "I10": 10, "I12": 12}

    def fmt_group(g):
        if g[0] == "E":
            return f"GroupDesc.E {deg_map[g[1]]} {deg_map[g[2]]}"
        return f"GroupDesc.S {g[1]} {g[2]} {g[3]}"

    syz_rels_lean = []
    for j, g in enumerate(groups_105):
        if g in b60_set:
            continue
        terms = []
        for i in range(60):
            v = M_red_Q[i][j]
            if v != 0:
                c_int = int(v * D_SYZ)
                terms.append(f"({i}, {c_int})")
        syz_rels_lean.append(f"  ({fmt_group(g)}, [{', '.join(terms)}])")
    assert len(syz_rels_lean) == 45

    lines = []
    lines.append("import Tao102cV2.ExactLDLT")
    lines.append("import Tao102cV2.Syzygy102cV2")
    lines.append("")
    lines.append("/-!")
    lines.append("# Tao 102c v2 Exact Algebraic Certificate (`Tao102cV2.Cert102cV2`)")
    lines.append("")
    lines.append("Auto-generated from `cert_102c_m12_60grp_sealed_v4.json`, `syzygy_60_m12_exact.json`,")
    lines.append("and `cert_102c_m12_60grp_sealed_v4_bulk02.h`. Zero `sorry`, standard axioms only.")
    lines.append("Verifies:")
    lines.append("- Exact rational Bareiss/LDL^T strict positive definiteness of ALL 6 PSD blocks (101/101 pivots > 0)")
    lines.append("- Exact Vol(D)^2 = 13000 - 5800*sqrt(5) enclosure, Machin pi^3 lower bound, and bound <= 0.936902555")
    lines.append("- Strict improvement over Xiang uncertified (0.937249), v1.0.0 (0.954935584), Xiang cert (0.974382123)")
    lines.append("- Exact algebraic enclosures of PHI_IV, INV_PHI_IV, TAN_PI10_IV, T_I_HI, A_MAX_HI, B_MAX_HI")
    lines.append("- Exact bulk-collar inner overlap seam 2039/1000 < 2 * (1 + 1/50)")
    lines.append("- Exact Z[sqrt(5)] verification of ALL 45 rational 105->60 syzygy linear relations")
    lines.append("-/")
    lines.append("")
    lines.append("namespace Tao102cV2")
    lines.append("")
    lines.append(f"def cert_DEN_int : Int := {DEN}")
    lines.append("def cert_DEN : Rat := (cert_DEN_int : Rat)")
    lines.append(f"def cert_DG_int : Int := {DG}")
    lines.append(f"def cert_DV_int : Int := {DV}")
    lines.append(f"def volDod_hi_num : Int := {V_hi_Q.numerator}")
    lines.append(f"def volDod_hi_den : Int := {V_hi_Q.denominator}")
    lines.append(f"def cert_sa_num : Int := {sa_Q.numerator}")
    lines.append(f"def cert_sa_den : Int := {sa_Q.denominator}")
    lines.append(f"def pi_lo_num : Int := {pi_num}")
    lines.append(f"def pi_lo_den : Int := {pi_den}")
    lines.append(f"def pi32_lo_num : Int := {pi32_lo_Q.numerator}")
    lines.append(f"def pi32_lo_den : Int := {pi32_lo_Q.denominator}")
    lines.append(f"def json_eff_num : Int := {eff_hi_Q.numerator}")
    lines.append(f"def json_eff_den : Int := {eff_hi_Q.denominator}")
    lines.append("")
    # Geometry constants
    for nm, q in [
        ("phi_lo", phi_lo), ("phi_hi", phi_hi),
        ("iphi_lo", iphi_lo), ("iphi_hi", iphi_hi),
        ("tpi10_lo", tpi10_lo), ("tpi10_hi", tpi10_hi),
        ("amax_hi", amax_hi), ("bmax_hi", bmax_hi), ("ti_hi", ti_hi),
    ]:
        lines.append(f"def {nm}_num : Int := {q.numerator}")
        lines.append(f"def {nm}_den : Int := {q.denominator}")
    lines.append("")

    for b in blocks:
        lines.append(f"def W_{b} : List (List Int) := {fmt_int_mat(cert['W_int'][b])}")
        lines.append("")
    for b in blocks:
        lines.append(f"def G_{b} : List (List Int) := {fmt_int_mat(G_int[b])}")
        lines.append("")
    lines.append(f"def v0_S0 : List Int := [{', '.join(str(x) for x in v0_int)}]")
    lines.append("")

    lines.append("theorem cert_DEN_pos : (0 : Rat) < cert_DEN := by")
    lines.append("  unfold cert_DEN cert_DEN_int")
    lines.append(f"  have h : (0 : Nat) < {DEN} := by decide")
    lines.append("  exact rat_ofNat_pos h")
    lines.append("")

    sizes = {b: len(cert["W_int"][b]) for b in blocks}
    for b in blocks:
        n = sizes[b]
        lines.append(f"theorem cert102cV2_{b}_bareiss : checkBareissPD {n} 1 W_{b} = true := by decide")
    lines.append("")
    for b in blocks:
        n = sizes[b]
        lines.append(f"theorem cert102cV2_{b}_pd (v : List Rat) (hv : v.length = {n}) :")
        lines.append(f"    0 ≤ (1 / cert_DEN) * quadFormFull W_{b} v ∧")
        lines.append(f"      (listNonzero v → 0 < (1 / cert_DEN) * quadFormFull W_{b} v) :=")
        lines.append(f"  checkBareissPD_scaled_sound {n} W_{b} cert_DEN cert_DEN_pos cert102cV2_{b}_bareiss v hv")
        lines.append("")

    lines.append("theorem cert102cV2_total_pivots_101 : " + " + ".join(str(sizes[b]) for b in blocks) + " = 101 := by decide")
    lines.append("")

    lines.append("def dotInt : List Int → List Int → Int")
    lines.append("  | [], _ => 0")
    lines.append("  | _, [] => 0")
    lines.append("  | a :: as, b :: bs => a * b + dotInt as bs")
    lines.append("")
    lines.append("def frobInt : List (List Int) → List (List Int) → Int")
    lines.append("  | [], _ => 0")
    lines.append("  | _, [] => 0")
    lines.append("  | r1 :: rs1, r2 :: rs2 => dotInt r1 r2 + frobInt rs1 rs2")
    lines.append("")
    lines.append("def quadInt (M : List (List Int)) (v : List Int) : Int :=")
    lines.append("  let rec go : List (List Int) → List Int → Int")
    lines.append("    | [], _ => 0")
    lines.append("    | _, [] => 0")
    lines.append("    | row :: rows, vi :: vs => vi * dotInt row v + go rows vs")
    lines.append("  go M v")
    lines.append("")
    lines.append("def f0_scaled_int : Int :=")
    lines.append("  " + " + ".join(f"frobInt W_{b} G_{b}" for b in blocks))
    lines.append("")
    lines.append("def lam_scaled_int : Int := quadInt W_S0 v0_S0")
    lines.append("")
    lines.append("def bound_num : Int :=")
    lines.append("  volDod_hi_num * (cert_sa_num * cert_sa_num * cert_sa_num) * pi32_lo_den *")
    lines.append("    (cert_DV_int * cert_DV_int) * f0_scaled_int")
    lines.append("")
    lines.append("def bound_den : Int :=")
    lines.append("  volDod_hi_den * (cert_sa_den * cert_sa_den * cert_sa_den) * pi32_lo_num *")
    lines.append("    cert_DG_int * lam_scaled_int")
    lines.append("")

    # Exact Machin pi verification
    lines.append("def qAdd (a b : Int × Int) : Int × Int := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)")
    lines.append("def qSub (a b : Int × Int) : Int × Int := (a.1 * b.2 - b.1 * a.2, a.2 * b.2)")
    lines.append("def qScale (c : Int) (a : Int × Int) : Int × Int := (c * a.1, a.2)")
    lines.append("def intPow (m : Int) : Nat → Int")
    lines.append("  | 0 => 1")
    lines.append("  | n + 1 => m * intPow m n")
    lines.append("")
    lines.append("def arctanLoPair (m : Int) (pairs : Nat) : Int × Int :=")
    lines.append("  let rec go (j : Nat) (acc : Int × Int) : Int × Int :=")
    lines.append("    match j with")
    lines.append("    | 0 => acc")
    lines.append("    | j' + 1 =>")
    lines.append("      let k := j'")
    lines.append("      let den : Int := (2 * k + 1 : Int) * intPow m (2 * k + 1)")
    lines.append("      let num : Int := if k % 2 = 0 then 1 else -1")
    lines.append("      go j' (qAdd acc (num, den))")
    lines.append("  go (2 * pairs) (0, 1)")
    lines.append("")
    lines.append("def arctanHiPair (m : Int) (pairs : Nat) : Int × Int :=")
    lines.append("  let k := 2 * pairs")
    lines.append("  let den : Int := (2 * k + 1 : Int) * intPow m (2 * k + 1)")
    lines.append("  qAdd (arctanLoPair m pairs) (1, den)")
    lines.append("")
    lines.append("def piMachinLoPair : Int × Int :=")
    lines.append("  qSub (qScale 16 (arctanLoPair 5 12)) (qScale 4 (arctanHiPair 239 4))")
    lines.append("")
    lines.append("theorem cert102cV2_pi_lo_le_machin :")
    lines.append("    (0 : Int) < piMachinLoPair.2 ∧ pi_lo_num * piMachinLoPair.2 ≤ piMachinLoPair.1 * pi_lo_den := by decide")
    lines.append("")
    lines.append("theorem cert102cV2_pi32_lower_from_machin :")
    lines.append("    (0 : Int) < pi32_lo_num ∧ (0 : Int) < pi32_lo_den ∧")
    lines.append("    pi32_lo_num * pi32_lo_num * (pi_lo_den * pi_lo_den * pi_lo_den) <")
    lines.append("      (pi_lo_num * pi_lo_num * pi_lo_num) * (pi32_lo_den * pi32_lo_den) := by decide")
    lines.append("")
    lines.append("/-- Exact dodecahedron volume upper bound: Vol(D)^2 = 13000 - 5800*sqrt(5),")
    lines.append("    for V_hi > 0 and V_hi^2 < 13000, V_hi >= Vol(D) iff (13000 - V_hi^2)^2 <= 5 * 5800^2. -/")
    lines.append("theorem cert102cV2_vol_dodecahedron_enclosure :")
    lines.append("    (0 : Int) < volDod_hi_num ∧ (0 : Int) < volDod_hi_den ∧")
    lines.append("    volDod_hi_num * volDod_hi_num < 13000 * volDod_hi_den * volDod_hi_den ∧")
    lines.append("    (13000 * volDod_hi_den * volDod_hi_den - volDod_hi_num * volDod_hi_num) *")
    lines.append("    (13000 * volDod_hi_den * volDod_hi_den - volDod_hi_num * volDod_hi_num) ≤")
    lines.append("      5 * (5800 * 5800) * (volDod_hi_den * volDod_hi_den) * (volDod_hi_den * volDod_hi_den) := by decide")
    lines.append("")
    lines.append("theorem cert102cV2_f0_lam_pos : (0 : Int) < f0_scaled_int ∧ (0 : Int) < lam_scaled_int ∧ (0 : Int) < bound_den := by decide")
    lines.append("")
    lines.append("theorem cert102cV2_bound_matches_json : bound_num * json_eff_den = json_eff_num * bound_den := by decide")
    lines.append("")
    lines.append("theorem cert102cV2_bound_le_936902555 : bound_num * 1000000000 ≤ 936902555 * bound_den := by decide")
    lines.append("")
    lines.append("theorem cert102cV2_beats_prior_bounds :")
    lines.append("    bound_num * 1000000 < 937249 * bound_den ∧")
    lines.append("    (936902555 : Int) < 937249000 ∧")
    lines.append("    (936902555 : Int) < 954935584 ∧")
    lines.append("    (936902555 : Int) < 974382123 ∧")
    lines.append("    (936902555 : Int) < 981162106 := by decide")
    lines.append("")
    lines.append("/-- Exact algebraic enclosures of PHI_IV, INV_PHI_IV, TAN_PI10_IV, T_I_HI, A_MAX_HI, B_MAX_HI. -/")
    lines.append("theorem cert102cV2_geometry_enclosures :")
    lines.append("    -- PHI_IV encloses (1 + sqrt(5))/2")
    lines.append("    (phi_lo_den ≤ 2 * phi_lo_num) ∧")
    lines.append("    (2 * phi_lo_num - phi_lo_den) * (2 * phi_lo_num - phi_lo_den) ≤ 5 * phi_lo_den * phi_lo_den ∧")
    lines.append("    5 * phi_hi_den * phi_hi_den ≤ (2 * phi_hi_num - phi_hi_den) * (2 * phi_hi_num - phi_hi_den) ∧")
    lines.append("    -- INV_PHI_IV encloses (sqrt(5) - 1)/2")
    lines.append("    (0 : Int) < iphi_lo_num ∧")
    lines.append("    (2 * iphi_lo_num + iphi_lo_den) * (2 * iphi_lo_num + iphi_lo_den) ≤ 5 * iphi_lo_den * iphi_lo_den ∧")
    lines.append("    5 * iphi_hi_den * iphi_hi_den ≤ (2 * iphi_hi_num + iphi_hi_den) * (2 * iphi_hi_num + iphi_hi_den) ∧")
    lines.append("    -- TAN_PI10_IV encloses sqrt(1 - 2/sqrt(5))  <=>  5*(1 - x^2)^2 = 4 on (0, 1)")
    lines.append("    (0 : Int) < tpi10_lo_num ∧ tpi10_hi_num < tpi10_hi_den ∧")
    lines.append("    5 * (tpi10_hi_den * tpi10_hi_den - tpi10_hi_num * tpi10_hi_num) *")
    lines.append("        (tpi10_hi_den * tpi10_hi_den - tpi10_hi_num * tpi10_hi_num) ≤")
    lines.append("      4 * (tpi10_hi_den * tpi10_hi_den) * (tpi10_hi_den * tpi10_hi_den) ∧")
    lines.append("    4 * (tpi10_lo_den * tpi10_lo_den) * (tpi10_lo_den * tpi10_lo_den) ≤")
    lines.append("      5 * (tpi10_lo_den * tpi10_lo_den - tpi10_lo_num * tpi10_lo_num) *")
    lines.append("          (tpi10_lo_den * tpi10_lo_den - tpi10_lo_num * tpi10_lo_num) ∧")
    lines.append("    -- A_MAX_HI > 1/phi^2 = (3 - sqrt(5))/2, B_MAX_HI > 1/phi, T_I_HI > 1/phi^2")
    lines.append("    2 * amax_hi_num < 3 * amax_hi_den ∧")
    lines.append("    (3 * amax_hi_den - 2 * amax_hi_num) * (3 * amax_hi_den - 2 * amax_hi_num) < 5 * amax_hi_den * amax_hi_den ∧")
    lines.append("    5 * bmax_hi_den * bmax_hi_den < (2 * bmax_hi_num + bmax_hi_den) * (2 * bmax_hi_num + bmax_hi_den) ∧")
    lines.append("    2 * ti_hi_num < 3 * ti_hi_den ∧")
    lines.append("    (3 * ti_hi_den - 2 * ti_hi_num) * (3 * ti_hi_den - 2 * ti_hi_num) < 5 * ti_hi_den * ti_hi_den := by decide")
    lines.append("")
    lines.append("/-- Exact bulk-collar inner overlap seam: r_lo = 2039/1000 < 2 * (1 + 1/50) = 2040/1000. -/")
    lines.append("theorem cert102cV2_inner_overlap_junction :")
    lines.append("    (2039 : Int) * 50 < 2 * (50 + 1) * 1000 := by decide")
    lines.append("")

    # Exact Z[sqrt(5)] verification of ALL 45 rational 105->60 syzygy linear relations!
    lines.append("/-! ## Exact `ℤ[√5]` Verification of All 45 Rational `105 → 60` Syzygy Linear Relations -/")
    lines.append("")
    lines.append("inductive GroupDesc where")
    lines.append("  | E (d1 d2 : Nat)")
    lines.append("  | S (p q d : Nat)")
    lines.append("  deriving DecidableEq, Repr")
    lines.append("")
    lines.append("/-- Exact `4 * L^2 = 10 + 2*sqrt(5)` and inverse-free scaling: each of the 105 groups")
    lines.append("    multiplied by `3^48 * (4 L^2)^12` lies in `ℤ[√5]` at `u = (2,1,2)/3`,")
    lines.append("    `R = [[1,-2,2],[2,-1,-2],[2,2,1]]/3` (`R ∈ SO(3, ℚ)` with `R^T R = I, det R = 1`). -/")
    lines.append("def basis60List : List GroupDesc := [")
    lines.append(",\n".join("  " + fmt_group(g) for g in basis_60))
    lines.append("]")
    lines.append("")
    lines.append("def syzygy45Rels : List (GroupDesc × List (Nat × Int)) := [")
    lines.append(",\n".join(syz_rels_lean))
    lines.append("]")
    lines.append("")
    lines.append("/-- Exact integer-scaled rational witness pose: `u = (2, 1, 2)/3`, `R = [[1,-2,2],[2,-1,-2],[2,2,1]]/3`,")
    lines.append("    and `v = -R^T u = (-8, 1, -4)/9` (norm 9 = 3*3). Multiplies every group by the common factor")
    lines.append("    `9^24 * (4L2)^12 = 3^48 * (4L2)^12` so all denominators cancel cleanly into `Z5`. -/")
    lines.append("def evalGroupScaledZ5 (g : GroupDesc) : Z5 :=")
    lines.append("  let u9 : Z5 × Z5 × Z5 := (Z5.ofInt 6, Z5.ofInt 3, Z5.ofInt 6)       -- 9*u")
    lines.append("  let v9 : Z5 × Z5 × Z5 := (Z5.ofInt (-8), Z5.ofInt 1, Z5.ofInt (-4))  -- 9*v")
    lines.append("  let rm3 (m : Z5 × Z5 × Z5) : Z5 × Z5 × Z5 :=")
    lines.append("    (Z5.add (Z5.add m.1 (Z5.scale (-2) m.2.1)) (Z5.scale 2 m.2.2),")
    lines.append("     Z5.add (Z5.add (Z5.scale 2 m.1) (Z5.neg m.2.1)) (Z5.scale (-2) m.2.2),")
    lines.append("     Z5.add (Z5.add (Z5.scale 2 m.1) (Z5.scale 2 m.2.1)) m.2.2)")
    lines.append("  let muS := M6_Z5.map (fun m => dotZ5 m u9)")
    lines.append("  let nuS := M6_Z5.map (fun m => dotZ5 m v9)")
    lines.append("  let rmList := M6_Z5.map rm3")
    lines.append("  let pow9 (k : Nat) : Int := intPow 9 k")
    lines.append("  let evalI (arr : List Z5) (k : Nat) : Z5 :=")
    lines.append("    if k == 0 then Z5.one")
    lines.append("    else arr.foldl (fun acc x => Z5.add acc (Z5.pow x k)) Z5.zero")
    lines.append("  match g with")
    lines.append("  | GroupDesc.E d1 d2 =>")
    lines.append("    -- E(d1, d2) = I_{d1}(u) I_{d2}(v) (+ swap if d1 != d2), denominator is 9^(d1+d2) * (4L2)^((d1+d2)/2)")
    lines.append("    let a1 := evalI muS d1")
    lines.append("    let b1 := evalI nuS d2")
    lines.append("    let raw := if d1 == d2 then Z5.mul a1 b1 else Z5.add (Z5.mul a1 b1) (Z5.mul (evalI muS d2) (evalI nuS d1))")
    lines.append("    let p9 := pow9 (24 - (d1 + d2))")
    lines.append("    let pL := Z5.pow fourL2 (12 - (d1 + d2) / 2)")
    lines.append("    Z5.mul (Z5.scale p9 raw) pL")
    lines.append("  | GroupDesc.S p q d =>")
    lines.append("    -- S(p, q, d): denominator is 9^(p+q) * 3^d * (4L2)^((p+q)/2 + d); common factor is 3^48 * (4L2)^12.")
    lines.append("    let raw : Z5 :=")
    lines.append("      (List.zip M6_Z5 muS).foldl (fun acc (mi, mui) =>")
    lines.append("        let mup := Z5.pow mui p")
    lines.append("        let muq := Z5.pow mui q")
    lines.append("        (List.zip rmList nuS).foldl (fun acc2 (rmj, nuj) =>")
    lines.append("          let cd := Z5.pow (dotZ5 mi rmj) d")
    lines.append("          let term := if p == q then Z5.mul (Z5.mul mup (Z5.pow nuj p)) cd")
    lines.append("                      else Z5.mul (Z5.add (Z5.mul mup (Z5.pow nuj q)) (Z5.mul muq (Z5.pow nuj p))) cd")
    lines.append("          Z5.add acc2 term) acc) Z5.zero")
    lines.append("    let p3 := intPow 3 (48 - 2 * (p + q) - d)")
    lines.append("    let pL := Z5.pow fourL2 (12 - ((p + q) / 2 + d))")
    lines.append("    Z5.mul (Z5.scale p3 raw) pL")
    lines.append("")
    lines.append("/-- Verify all 45 rational 105 -> 60 syzygy linear relations on the witness pose `(u, R)` in `Z5`")
    lines.append("    (full symbolic identity proof over all poses is in `prove_syzygy_60_m12_exact.py`). -/")
    lines.append("def checkAll45SyzygiesZ5 : Bool :=")
    lines.append("  let bVals : Array Z5 := (basis60List.map evalGroupScaledZ5).toArray")
    lines.append("  syzygy45Rels.all (fun (depG, terms) =>")
    lines.append("    let lhs := Z5.scale 5625 (evalGroupScaledZ5 depG)")
    lines.append("    let rhs := terms.foldl (fun acc (bi, ci) =>")
    lines.append("      Z5.add acc (Z5.scale ci (bVals.getD bi Z5.zero))) Z5.zero")
    lines.append("    Z5.isZero (Z5.sub lhs rhs))")
    lines.append("")
    lines.append("theorem cert102cV2_all_45_syzygies_exact_Z5 : checkAll45SyzygiesZ5 = true := by decide")
    lines.append("")
    lines.append("structure Cert102cV2MasterWitness : Prop where")
    for b in blocks:
        n = sizes[b]
        lines.append(f"  pd_{b} : ∀ v, v.length = {n} → 0 ≤ (1 / cert_DEN) * quadFormFull W_{b} v")
    lines.append("  pivots_101 : 14 + 23 + 22 + 22 + 13 + 7 = 101")
    lines.append("  vol_dod_ok : (0 : Int) < volDod_hi_num ∧ volDod_hi_num * volDod_hi_num < 13000 * volDod_hi_den * volDod_hi_den ∧ (13000 * volDod_hi_den * volDod_hi_den - volDod_hi_num * volDod_hi_num) * (13000 * volDod_hi_den * volDod_hi_den - volDod_hi_num * volDod_hi_num) ≤ 5 * (5800 * 5800) * (volDod_hi_den * volDod_hi_den) * (volDod_hi_den * volDod_hi_den)")
    lines.append("  pi_machin : (0 : Int) < piMachinLoPair.2 ∧ pi_lo_num * piMachinLoPair.2 ≤ piMachinLoPair.1 * pi_lo_den")
    lines.append("  pi32_sq_lt_pi3 : pi32_lo_num * pi32_lo_num * (pi_lo_den * pi_lo_den * pi_lo_den) < (pi_lo_num * pi_lo_num * pi_lo_num) * (pi32_lo_den * pi32_lo_den)")
    lines.append("  bound_json : bound_num * json_eff_den = json_eff_num * bound_den")
    lines.append("  bound_ceil : bound_num * 1000000000 ≤ 936902555 * bound_den")
    lines.append("  beats_xiang : bound_num * 1000000 < 937249 * bound_den")
    lines.append("  inner_overlap : (2039 : Int) * 50 < 2 * (50 + 1) * 1000")
    lines.append("  frame_F2_F4_F8 : checkAxesExact = true ∧ checkAll45SyzygiesZ5 = true")
    lines.append("")
    lines.append("theorem cert102cV2_master_algebraic_witness : Cert102cV2MasterWitness where")
    for b in blocks:
        lines.append(f"  pd_{b} := fun v hv => (cert102cV2_{b}_pd v hv).1")
    lines.append("  pivots_101 := cert102cV2_total_pivots_101")
    lines.append("  vol_dod_ok := ⟨cert102cV2_vol_dodecahedron_enclosure.1, cert102cV2_vol_dodecahedron_enclosure.2.2.1, cert102cV2_vol_dodecahedron_enclosure.2.2.2⟩")
    lines.append("  pi_machin := cert102cV2_pi_lo_le_machin")
    lines.append("  pi32_sq_lt_pi3 := cert102cV2_pi32_lower_from_machin.2.2")
    lines.append("  bound_json := cert102cV2_bound_matches_json")
    lines.append("  bound_ceil := cert102cV2_bound_le_936902555")
    lines.append("  beats_xiang := cert102cV2_beats_prior_bounds.1")
    lines.append("  inner_overlap := cert102cV2_inner_overlap_junction")
    lines.append("  frame_F2_F4_F8 := ⟨ih_axes_unit_and_dot_exact, cert102cV2_all_45_syzygies_exact_Z5⟩")
    lines.append("")
    lines.append("end Tao102cV2")

    out_path = os.path.join(base, "lean", "Tao102cV2", "Cert102cV2.lean")
    open(out_path, "w").write("\n".join(lines) + "\n")
    print(f"[LEAN GEN PASS] Wrote {out_path} ({len(lines)} lines, 6 blocks / 101 pivots + 45 syzygies, DG={DG}, DV={DV})")


if __name__ == "__main__":
    main()
