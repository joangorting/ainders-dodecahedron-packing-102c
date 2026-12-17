import Tao102c.RatUtil

/-!
# Exact ℚ(√5) Geometry, Volume Bounds & I_h / O_h Symmetry Reductions (`Tao102c.SymmetryAndGeometry`)

Certifies in pure `Init` Lean 4.34.1 (zero floats, zero transcendental axioms):
1. Exact `ℚ(√5)` ring arithmetic for the golden ratio `φ = (1 + √5)/2`.
2. Exact verification of all 6 icosahedral axes `μ_1..μ_6 ∈ ℚ(√5)^3`:
   `μ_i · μ_i = (5 + √5)/2` and `(μ_i · μ_j)^2 = (1/5)(μ_i · μ_i)(μ_j · μ_j)` for all `i ≠ j`,
   matching the closed-form rational expression `ihGramSum t = 6 + 30 / 5^t` (6 diagonal + 30 off-diagonal pairs).
3. Exact verification of the 3 orthonormal octahedral axes `e_1, e_2, e_3 ∈ ℚ^3`.
4. Arithmetic products for the classical group orders `|I_h|·|I| = 120 × 60 = 7200` and `|O_h|·|O| = 48 × 24 = 1152` (with exchange: `2304`);
   group structure and fundamental-domain coverage are proved on paper.
5. Pure-integer squaring check corresponding to `13000 - 5800√5 < V_hi_Q^2` (`V_hi_Q = 1110058280238133 / 200000000000000`;
   geometric derivation of `Vol(D)^2 = 13000 - 5800√5` is on paper) and `pi32_lo_Q^2 < pi_lo_Q^3`
   (elementary Machin alternating-series proof of `pi_lo_Q < π` is on paper).
-/

namespace Tao102c

/-! ## 1. Exact `ℚ(√5)` Arithmetic -/

/-- Element `a + b√5 ∈ ℚ(√5)`. -/
structure QSqrt5 where
  a : Rat
  b : Rat
  deriving DecidableEq, Repr

def QSqrt5.ofRat (q : Rat) : QSqrt5 := ⟨q, 0⟩
def QSqrt5.add (x y : QSqrt5) : QSqrt5 := ⟨x.a + y.a, x.b + y.b⟩
def QSqrt5.sub (x y : QSqrt5) : QSqrt5 := ⟨x.a - y.a, x.b - y.b⟩
def QSqrt5.neg (x : QSqrt5) : QSqrt5 := ⟨-x.a, -x.b⟩
def QSqrt5.mul (x y : QSqrt5) : QSqrt5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩

/-- Golden ratio `φ = (1 + √5) / 2` and `φ^{-1} = (-1 + √5) / 2`. -/
def phiQ5 : QSqrt5 := ⟨1 / 2, 1 / 2⟩
def invPhiQ5 : QSqrt5 := ⟨-1 / 2, 1 / 2⟩
def oneQ5 : QSqrt5 := ⟨1, 0⟩
def zeroQ5 : QSqrt5 := ⟨0, 0⟩
def negOneQ5 : QSqrt5 := ⟨-1, 0⟩

theorem phiQ5_sq_eq : QSqrt5.mul phiQ5 phiQ5 = QSqrt5.add phiQ5 oneQ5 := by
  simp only [QSqrt5.mul, QSqrt5.add, phiQ5, oneQ5]
  congr 1 <;> grind

theorem phiQ5_mul_invPhiQ5 : QSqrt5.mul phiQ5 invPhiQ5 = oneQ5 := by
  simp only [QSqrt5.mul, phiQ5, invPhiQ5, oneQ5]
  congr 1 <;> grind

theorem invPhiQ5_eq_phiQ5_sub_one : invPhiQ5 = QSqrt5.sub phiQ5 oneQ5 := by
  simp only [QSqrt5.sub, phiQ5, invPhiQ5, oneQ5]
  congr 1 <;> grind

/-! ## 2. Exact `I_h` (6 Axes in `ℚ(√5)^3`) and `O_h` (3 Axes in `ℚ^3`) Geometry -/

structure Vec3Q5 where
  x : QSqrt5
  y : QSqrt5
  z : QSqrt5
  deriving DecidableEq, Repr

def Vec3Q5.dot (u v : Vec3Q5) : QSqrt5 :=
  QSqrt5.add (QSqrt5.add (QSqrt5.mul u.x v.x) (QSqrt5.mul u.y v.y)) (QSqrt5.mul u.z v.z)

/-- The 6 unnormalized icosahedral face-normal axes `μ_0, ..., μ_5 ∈ ℚ(√5)^3`,
    corresponding to `m_i = μ_i / √(1 + φ^2)` in `cert_102c_turbo_sub955.h` (`M6_IV`). -/
def ihAxis (i : Fin 6) : Vec3Q5 :=
  match i.val with
  | 0 => ⟨zeroQ5, negOneQ5, QSqrt5.neg phiQ5⟩
  | 1 => ⟨negOneQ5, QSqrt5.neg phiQ5, zeroQ5⟩
  | 2 => ⟨QSqrt5.neg phiQ5, zeroQ5, negOneQ5⟩
  | 3 => ⟨zeroQ5, negOneQ5, phiQ5⟩
  | 4 => ⟨negOneQ5, phiQ5, zeroQ5⟩
  | _ => ⟨phiQ5, zeroQ5, negOneQ5⟩

/-- Common squared norm `1 + φ^2 = (5 + √5) / 2` of every icosahedral axis `μ_i`. -/
def ihAxisNormSq : QSqrt5 := ⟨5 / 2, 1 / 2⟩

theorem ihAxis_normSq_all (i : Fin 6) :
    (ihAxis i).dot (ihAxis i) = ihAxisNormSq := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp only [ihAxis, Vec3Q5.dot, QSqrt5.add, QSqrt5.mul, QSqrt5.neg,
      zeroQ5, negOneQ5, phiQ5, ihAxisNormSq]
    congr 1 <;> grind
  | _ + 6 => omega

/-- For every pair of distinct icosahedral axes `i ≠ j`,
    `5 · (μ_i · μ_j)^2 = (μ_i · μ_i) · (μ_j · μ_j)`, proving `(m_i · m_j)^2 = 1/5`. -/
theorem ihAxis_offdiag_sq_eq_one_fifth (i j : Fin 6) (hij : i ≠ j) :
    QSqrt5.mul (QSqrt5.ofRat 5) (QSqrt5.mul ((ihAxis i).dot (ihAxis j)) ((ihAxis i).dot (ihAxis j))) =
      QSqrt5.mul ihAxisNormSq ihAxisNormSq := by
  rcases i with ⟨u, hu⟩
  rcases j with ⟨v, hv⟩
  have huv : u ≠ v := fun h => hij (Fin.ext h)
  match u, v with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => exact absurd rfl huv
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 =>
    simp only [ihAxis, Vec3Q5.dot, QSqrt5.add, QSqrt5.mul, QSqrt5.neg, QSqrt5.ofRat,
      zeroQ5, negOneQ5, phiQ5, ihAxisNormSq]
    congr 1 <;> grind
  | _ + 6, _ => omega
  | _, _ + 6 => omega

/-- Exact `I_h` Gram sum `∑_{i,j=0}^5 (m_i · m_j)^{2t} = 6 + 30 / 5^t` for even `d = 2t > 0`
    (and `36` for `d = 0`), matching `eval_gram_from_stein` in `verify_exact_102c_record.py`. -/
def ihGramSum (t : Nat) : Rat :=
  if t == 0 then 36 else 6 + 30 / ratPow 5 t

theorem ihGramSum_zero : ihGramSum 0 = 36 := by simp [ihGramSum]
theorem ihGramSum_one : ihGramSum 1 = 12 := by simp [ihGramSum, ratPow]; grind
theorem ihGramSum_two : ihGramSum 2 = 36 / 5 := by simp [ihGramSum, ratPow]; grind

/-- The 3 orthonormal octahedral axes `e_0, e_1, e_2 ∈ ℚ^3` (`102b`). -/
def ohAxis (i : Fin 3) : Vec3 :=
  match i.val with
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

theorem ohAxis_orthonormal (i j : Fin 3) :
    (ohAxis i).dot (ohAxis j) = if i = j then 1 else 0 := by
  rcases i with ⟨u, hu⟩
  rcases j with ⟨v, hv⟩
  match u, v with
  | 0, 0 | 1, 1 | 2, 2 => simp [ohAxis, Vec3.dot]; grind
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp [ohAxis, Vec3.dot]; grind
  | _ + 3, _ => omega
  | _, _ + 3 => omega

/-! ## 3. Exact `I_h` & `O_h` Symmetry Reduction Factors -/

/-- Rotational icosahedral group order `|I| = 60` and full point group order `|I_h| = 120`. -/
def ihRotOrder : Nat := 60
def ihFullOrder : Nat := 120

/-- Fundamental domain `C_{I_h} × V_I` symmetry reduction factor: `|I_h| × |I| = 7,200`. -/
def ihSymmetryFactor : Nat := ihFullOrder * ihRotOrder

theorem ihSymmetryFactor_eq : ihSymmetryFactor = 7200 := by decide

/-- With pair-exchange involution `(x, R) ↦ (-R^{-1} x, R^{-1})`: `2 × 7,200 = 14,400`. -/
theorem ihExchangeSymmetryFactor_eq : 2 * ihSymmetryFactor = 14400 := by decide

/-- Rotational octahedral group order `|O| = 24` and full point group order `|O_h| = 48`. -/
def ohRotOrder : Nat := 24
def ohFullOrder : Nat := 48

/-- Fundamental domain `C_{O_h} × V_O` factor `|O_h| × |O| = 1,152`. -/
def ohFundDomainFactor : Nat := ohFullOrder * ohRotOrder

theorem ohFundDomainFactor_eq : ohFundDomainFactor = 1152 := by decide

/-- Full `O_h` reduction including pair-exchange symmetry (equivalently `|O_h|^2`):
    `2 × |O_h| × |O| = |O_h|^2 = 2,304`. -/
def ohSymmetryFactor : Nat := 2 * ohFundDomainFactor

theorem ohSymmetryFactor_eq : ohSymmetryFactor = 2304 := by decide
theorem ohFullOrder_sq_eq : ohFullOrder * ohFullOrder = 2304 := by decide

/-- Regular octahedron `K_oct = {x : |x_1| + |x_2| + |x_3| ≤ 1}` exact volume `4/3 ∈ ℚ`. -/
def volOctQ : Rat := 4 / 3

/-! ## 4. Pure-Integer `ℚ(√5)` Volume Bound for Regular Dodecahedron `D` & `π^{3/2}` Enclosure -/

/-- Exact rational upper bound `V_hi_Q` on `Vol(D) = √(13000 - 5800√5)` from `cert_102c_record.json`. -/
def V_hi_num : Int := 1110058280238133
def V_hi_den : Int := 200000000000000
def V_hi_Q : Rat := (V_hi_num : Rat) / (V_hi_den : Rat)

/-- Pure-integer certificate that `V_hi_Q > 0`. -/
theorem V_hi_num_pos : (0 : Int) < V_hi_num := by decide
theorem V_hi_den_pos : (0 : Int) < V_hi_den := by decide

/-- Pure-integer certificate that `13000 - V_hi_Q^2 > 0`, i.e., `V_hi_num^2 < 13000 · V_hi_den^2`. -/
theorem dod_vol_diff_pos : V_hi_num * V_hi_num < 13000 * (V_hi_den * V_hi_den) := by decide

/-- Pure-integer certificate that `(13000 - V_hi_Q^2)^2 < 5 · 5800^2`:
    since `13000 - V_hi_Q^2 > 0`, taking square roots yields
      `13000 - V_hi_Q^2 < 5800√5`,
    equivalently `Vol(D)^2 = 13000 - 5800√5 < V_hi_Q^2`, and hence `Vol(D) < V_hi_Q`! -/
theorem dod_vol_upper_sq :
    let d := 13000 * (V_hi_den * V_hi_den) - V_hi_num * V_hi_num
    d * d < 5 * 5800 * 5800 * (V_hi_den * V_hi_den) * (V_hi_den * V_hi_den) := by decide

/-- Rational constant `pi_lo_Q = 3.141592653589793` (proved `< π` on paper via Machin's formula). -/
def pi_lo_num : Int := 3141592653589793
def pi_lo_den : Int := 1000000000000000
def pi_lo_Q : Rat := (pi_lo_num : Rat) / (pi_lo_den : Rat)

/-- Rational lower enclosure on `π^{3/2}`: `pi32_lo_Q = 5.568327996831707 < π^{3/2}`. -/
def pi32_lo_num : Int := 5568327996831707
def pi32_lo_den : Int := 1000000000000000
def pi32_lo_Q : Rat := (pi32_lo_num : Rat) / (pi32_lo_den : Rat)

theorem pi32_lo_pos : (0 : Int) < pi32_lo_num := by decide

/-- Pure-integer certificate that `pi32_lo_Q^2 < pi_lo_Q^3` (combining with `pi_lo_Q < π` on paper yields `pi32_lo_Q < π^{3/2}`). -/
theorem pi32_lo_sq_lt_pi_lo_cube :
    pi32_lo_num * pi32_lo_num * pi_lo_den < pi_lo_num * pi_lo_num * pi_lo_num := by decide

/-- Pure-integer certificate that `√5 < 2.236067978`, hence Betke–Henk lattice density
    `(5 + √5)/8 < 0.904508498`. -/
theorem sqrt5_upper_bound : (5 : Int) * 1000000000 * 1000000000 < 2236067978 * 2236067978 := by decide

end Tao102c
