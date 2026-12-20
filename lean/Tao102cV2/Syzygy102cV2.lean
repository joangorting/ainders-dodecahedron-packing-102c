import Tao102cV2.RatUtil

/-!
# Exact `ℚ(√5)` Icosahedral Frame Identities (`Tao102cV2.Syzygy102cV2`)

Pure-`Init` (zero Mathlib) kernel-checked proof in `ℤ[√5][x₁, x₂, x₃]` of the three
fundamental icosahedral 5-fold frame identities driving the `105 → 60` syzygy reduction:
  - `F₂(x) := ∑ᵢ (mᵢ · x)² - 2‖x‖² = 0`
  - `F₄(x) := ∑ᵢ (mᵢ · x)⁴ - (6/5)‖x‖⁴ = 0`
  - `F₈(x) := ∑ᵢ (mᵢ · x)⁸ - (28/15)‖x‖² ∑ᵢ (mᵢ · x)⁶ + (14/15)‖x‖⁸ = 0`
plus exact unit-norm (`‖m̃ᵢ‖² = L²`) and pairwise inner-product (`5 (m̃ᵢ · m̃ⱼ)² = L⁴`)
theorems for all 6 icosahedral axes `m̃₁, …, m̃₆ ∈ ℤ[√5]³` scaled by `2` so all entries
are pure integers in `ℤ[√5]`.
-/

namespace Tao102cV2

/-- Exact element `a + b * √5` of `ℤ[√5]`. -/
structure Z5 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Z5

def zero : Z5 := ⟨0, 0⟩
def one : Z5 := ⟨1, 0⟩
def ofInt (n : Int) : Z5 := ⟨n, 0⟩
def add (x y : Z5) : Z5 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Z5) : Z5 := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : Z5) : Z5 := ⟨-x.a, -x.b⟩
def mul (x y : Z5) : Z5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def scale (c : Int) (x : Z5) : Z5 := ⟨c * x.a, c * x.b⟩

def pow (x : Z5) : Nat → Z5
  | 0 => one
  | n + 1 => mul x (pow x n)

def isZero (x : Z5) : Bool := x.a == 0 && x.b == 0

end Z5

/-- Exact `2 * φ = 1 + √5 ∈ ℤ[√5]`. -/
def twoPhi : Z5 := ⟨1, 1⟩

/-- Exact `4 * L² = 4 * (1 + φ²) = 10 + 2√5 ∈ ℤ[√5]`. -/
def fourL2 : Z5 := ⟨10, 2⟩

/-- The 6 icosahedral 5-fold axes scaled by `2` (so `‖m2ᵢ‖² = 4 L² = 10 + 2√5` exactly in `ℤ[√5]`):
    `m2ᵢ = 2 * m̃ᵢ = 2 * L * mᵢ`. -/
def M6_Z5 : List (Z5 × Z5 × Z5) := [
  (Z5.zero, Z5.ofInt (-2), Z5.neg twoPhi),
  (Z5.ofInt (-2), Z5.neg twoPhi, Z5.zero),
  (Z5.neg twoPhi, Z5.zero, Z5.ofInt (-2)),
  (Z5.zero, Z5.ofInt (-2), twoPhi),
  (Z5.ofInt (-2), twoPhi, Z5.zero),
  (twoPhi, Z5.zero, Z5.ofInt (-2))
]

def dotZ5 (u v : Z5 × Z5 × Z5) : Z5 :=
  Z5.add (Z5.add (Z5.mul u.1 v.1) (Z5.mul u.2.1 v.2.1)) (Z5.mul u.2.2 v.2.2)

/-- Exact check that every axis `m2ᵢ` satisfies `‖m2ᵢ‖² = 4 L²` and every distinct pair
    satisfies `5 (m2ᵢ · m2ⱼ)² = (4 L²)²`, i.e., `‖mᵢ‖ = 1` and `|mᵢ · mⱼ| = 1/√5`. -/
def checkAxesExact : Bool :=
  let fourL4 := Z5.mul fourL2 fourL2
  let rec checkAll : Nat → List (Z5 × Z5 × Z5) → Bool
    | _, [] => true
    | i, v :: vs =>
      let normOk := decide (dotZ5 v v = fourL2)
      let pairsOk := vs.all (fun w =>
        let d := dotZ5 v w
        decide (Z5.scale 5 (Z5.mul d d) = fourL4))
      normOk && pairsOk && checkAll (i + 1) vs
  checkAll 0 M6_Z5

theorem ih_axes_unit_and_dot_exact : checkAxesExact = true := by decide

/-- Multinomial coefficient `(n)! / (i! j! k!)` for `i + j + k = n`. -/
def multinom3 (n i j k : Nat) : Int :=
  ((natFact n) / (natFact i * natFact j * natFact k) : Nat)

/-- Coefficient of `x₁^i x₂^j x₃^k` in `∑_{m ∈ M6_Z5} (m · x)^n` (exact in `ℤ[√5]`). -/
def coeffSumPow (n i j k : Nat) : Z5 :=
  let mc := multinom3 n i j k
  M6_Z5.foldl (fun acc v =>
    let term := Z5.mul (Z5.mul (Z5.pow v.1 i) (Z5.pow v.2.1 j)) (Z5.pow v.2.2 k)
    Z5.add acc (Z5.scale mc term)) Z5.zero

/-- Coefficient of `x₁^i x₂^j x₃^k` in `(x₁² + x₂² + x₃²)^m` (exact `Int`, 0 if any odd). -/
def coeffNormPow (m i j k : Nat) : Int :=
  if i % 2 == 0 && j % 2 == 0 && k % 2 == 0 && (i / 2 + j / 2 + k / 2 == m) then
    multinom3 m (i / 2) (j / 2) (k / 2)
  else 0

/-- Coefficient of `x₁^i x₂^j x₃^k` in `(x₁² + x₂² + x₃²) * ∑ (m · x)^6`. -/
def coeffNormTimesSum6 (i j k : Nat) : Z5 :=
  let t1 := if i ≥ 2 then coeffSumPow 6 (i - 2) j k else Z5.zero
  let t2 := if j ≥ 2 then coeffSumPow 6 i (j - 2) k else Z5.zero
  let t3 := if k ≥ 2 then coeffSumPow 6 i j (k - 2) else Z5.zero
  Z5.add (Z5.add t1 t2) t3

/-- Check a homogeneous trivariate polynomial predicate across ALL monomials `i + j + k = deg`. -/
def checkAllMonomials (deg : Nat) (pred : Nat → Nat → Nat → Bool) : Bool :=
  (List.range (deg + 1)).all (fun i =>
    (List.range (deg + 1 - i)).all (fun j =>
      pred i j (deg - i - j)))

/-- **THEOREM (Exact Symbolic `F₂(x) = 0` in `ℤ[√5][x₁, x₂, x₃]`):**
    For ALL monomials `x₁^i x₂^j x₃^k` of degree 2,
    `[x₁^i x₂^j x₃^k] (∑ (m2 · x)² - 2 (4 L²) ‖x‖²) = 0`. -/
theorem ih_frame_F2_zero :
    checkAllMonomials 2 (fun i j k =>
      let lhs := coeffSumPow 2 i j k
      let rhs := Z5.scale (2 * coeffNormPow 1 i j k) fourL2
      Z5.isZero (Z5.sub lhs rhs)) = true := by decide

/-- **THEOREM (Exact Symbolic `F₄(x) = 0` in `ℤ[√5][x₁, x₂, x₃]`):**
    For ALL monomials `x₁^i x₂^j x₃^k` of degree 4,
    `[x₁^i x₂^j x₃^k] (5 ∑ (m2 · x)⁴ - 6 (4 L²)² ‖x‖⁴) = 0`. -/
theorem ih_frame_F4_zero :
    checkAllMonomials 4 (fun i j k =>
      let lhs := Z5.scale 5 (coeffSumPow 4 i j k)
      let rhs := Z5.scale (6 * coeffNormPow 2 i j k) (Z5.pow fourL2 2)
      Z5.isZero (Z5.sub lhs rhs)) = true := by decide

/-- **THEOREM (Exact Symbolic `F₈(x) = 0` in `ℤ[√5][x₁, x₂, x₃]`):**
    For ALL monomials `x₁^i x₂^j x₃^k` of degree 8,
    `[x₁^i x₂^j x₃^k] (15 ∑ (m2 · x)⁸ - 28 (4 L²) ‖x‖² ∑ (m2 · x)⁶ + 14 (4 L²)⁴ ‖x‖⁸) = 0`. -/
theorem ih_frame_F8_zero :
    checkAllMonomials 8 (fun i j k =>
      let t1 := Z5.scale 15 (coeffSumPow 8 i j k)
      let t2 := Z5.mul (Z5.scale 28 fourL2) (coeffNormTimesSum6 i j k)
      let t3 := Z5.scale (14 * coeffNormPow 4 i j k) (Z5.pow fourL2 4)
      Z5.isZero (Z5.add (Z5.sub t1 t2) t3)) = true := by decide

end Tao102cV2
