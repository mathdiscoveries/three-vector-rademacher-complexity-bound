/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# Palomar Challenge: Sharp `(1 + √2) / 2` Three-Vector Finite-Class Rademacher Complexity Bound

Standalone Palomar Comparator specification (`comparator.json`) for
`ThreeVectorRademacher`. Exposes seven tactic-free public definitions
(`sign`, `IsUnitBall`, `radMaxThree`, `radHinge`, and the named sharpness
witness `hybridV1`, `hybridV2`, `hybridV3`) and all 7 compared
theorem statements (the sharp `(1 + √2) / 2` three-vector Rademacher
bound for three vectors in the closed Euclidean unit ball of `ℝⁿ` for `n ≥ 1`,
the sharp shifted-hinge bound `radHinge v ≤ (√2 - 1) / 2` for every natural
number `n` and every `v : Fin n → ℝ` satisfying `IsUnitBall v`,
universal exact attainment for all `n ≥ 2` (existentially and by the named
witness), direct dimension-`2` exactness,
failure of the bound for every `n ≥ 1` and radius `R > (1 + √2) / 2`, and a
6-state equiprobable mean-zero unit-variance triple attaining expected maximum
`√(3 / 2) > (1 + √2) / 2` (joint sign symmetry is a property of the displayed
6-row proof witness in `ThreeVectorRademacher/Basic.lean` rather than an
explicit conjunct of the compared existential statement)) with `sorry` proofs;
`Solution.lean` re-exports the complete pure-kernel proofs from
`ThreeVectorRademacher`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ThreeVectorRademacher

/-- Sign function mapping `Bool` to `±1` in `ℝ`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- A vector `v : Fin n → ℝ` lies in the closed Euclidean unit ball `B₂(ℝⁿ)`. -/
def IsUnitBall {n : ℕ} (v : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, (v i) ^ 2) ≤ 1

/-- Finite-class Rademacher complexity of three vectors `v₁, v₂, v₃ ∈ ℝⁿ`:
`E_ε[max(⟨ε, v₁⟩, ⟨ε, v₂⟩, ⟨ε, v₃⟩)]`. -/
noncomputable def radMaxThree {n : ℕ} (v₁ v₂ v₃ : Fin n → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) *
    ∑ ε : Fin n → Bool,
      max (max (∑ i : Fin n, sign (ε i) * v₁ i) (∑ i : Fin n, sign (ε i) * v₂ i))
          (∑ i : Fin n, sign (ε i) * v₃ i)

/-- Single-vector Rademacher shifted hinge at threshold `t* = 2 - √2`:
`radHinge v = E_ε[(⟨ε, v⟩ - (2 - √2))₊]`. -/
noncomputable def radHinge {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) *
    ∑ ε : Fin n → Bool, max ((∑ i : Fin n, sign (ε i) * v i) - (2 - Real.sqrt 2)) 0

/-- First vector of the sharpness witness in `ℝⁿ`: `v₁ = (1/√2, 1/√2, 0, …, 0)`. -/
noncomputable def hybridV1 (n : ℕ) : Fin n → ℝ :=
  fun i => if i.val = 0 then 1 / Real.sqrt 2 else if i.val = 1 then 1 / Real.sqrt 2 else 0

/-- Second vector of the sharpness witness in `ℝⁿ`: `v₂ = (1/√2, -1/√2, 0, …, 0)`. -/
noncomputable def hybridV2 (n : ℕ) : Fin n → ℝ :=
  fun i => if i.val = 0 then 1 / Real.sqrt 2 else if i.val = 1 then -(1 / Real.sqrt 2) else 0

/-- Third vector of the sharpness witness in `ℝⁿ`: `v₃ = (-1, 0, …, 0)`. -/
def hybridV3 (n : ℕ) : Fin n → ℝ :=
  fun i => if i.val = 0 then -1 else 0

/-- Main theorem: for every `n ≥ 1` and every three vectors in the closed Euclidean unit ball,
the three-vector finite-class Rademacher complexity is at most `(1 + √2) / 2`. -/
theorem rademacher_max_three_le
    (n : ℕ) (hn : 1 ≤ n)
    (v₁ v₂ v₃ : Fin n → ℝ)
    (h₁ : IsUnitBall v₁) (h₂ : IsUnitBall v₂) (h₃ : IsUnitBall v₃) :
    radMaxThree v₁ v₂ v₃ ≤ (1 + Real.sqrt 2) / 2 := by
  sorry

/-- Sharp single-vector shifted-hinge theorem: for every `n` and every `v` in the closed
Euclidean unit ball, `E_ε[(⟨ε, v⟩ - (2 - √2))₊] ≤ (√2 - 1) / 2`. -/
theorem rademacher_hinge_le
    (n : ℕ) (v : Fin n → ℝ) (hv : IsUnitBall v) :
    radHinge v ≤ (Real.sqrt 2 - 1) / 2 := by
  sorry

/-- Universal exact attainment for all `n ≥ 2`: there exist three unit-ball vectors in `ℝⁿ`
achieving `radMaxThree v₁ v₂ v₃ = (1 + √2) / 2`. -/
theorem rademacher_max_three_sharp_all_n (n : ℕ) (hn : 2 ≤ n) :
    ∃ v₁ v₂ v₃ : Fin n → ℝ,
      IsUnitBall v₁ ∧ IsUnitBall v₂ ∧ IsUnitBall v₃ ∧
      radMaxThree v₁ v₂ v₃ = (1 + Real.sqrt 2) / 2 := by
  sorry

/-- Universal exact attainment by the named witness: for all `n ≥ 2` the three vectors
`hybridV1 n = (1/√2, 1/√2, 0, …)`, `hybridV2 n = (1/√2, -1/√2, 0, …)` and
`hybridV3 n = (-1, 0, …)` lie in the closed unit ball of `ℝⁿ` and achieve
`radMaxThree = (1 + √2) / 2`. -/
theorem rademacher_max_three_sharp_hybrid (n : ℕ) (hn : 2 ≤ n) :
    IsUnitBall (hybridV1 n) ∧ IsUnitBall (hybridV2 n) ∧ IsUnitBall (hybridV3 n) ∧
    radMaxThree (hybridV1 n) (hybridV2 n) (hybridV3 n) = (1 + Real.sqrt 2) / 2 := by
  sorry

/-- Complete direct proof in dimension `n = 2` for all unit-ball triples. -/
theorem rademacher_max_three_n2_exact
    (v₁ v₂ v₃ : Fin 2 → ℝ)
    (h₁ : IsUnitBall v₁) (h₂ : IsUnitBall v₂) (h₃ : IsUnitBall v₃) :
    radMaxThree v₁ v₂ v₃ ≤ (1 + Real.sqrt 2) / 2 := by
  sorry

/-- Sufficient radius threshold for failure in every dimension `n ≥ 1`: for any `R > (1 + √2) / 2`,
there exist three vectors in `ℝⁿ` of squared norms `R²`, `R²`, and `0` whose three-vector
Rademacher complexity strictly exceeds `(1 + √2) / 2`. (The interval `1 < R ≤ (1 + √2) / 2` is
outside the premise; in dimension `n = 1` the bound still holds for every triple of radius up to
`(1 + √2) / 2`.) -/
theorem strict_necessity_unit_ball (n : ℕ) (hn : 1 ≤ n) (R : ℝ)
    (hR : (1 + Real.sqrt 2) / 2 < R) :
    ∃ v₁ v₂ v₃ : Fin n → ℝ,
      (∑ i : Fin n, (v₁ i) ^ 2) = R ^ 2 ∧
      (∑ i : Fin n, (v₂ i) ^ 2) = R ^ 2 ∧
      (∑ i : Fin n, (v₃ i) ^ 2) = 0 ∧
      (1 + Real.sqrt 2) / 2 < radMaxThree v₁ v₂ v₃ := by
  sorry

/-- Six-state mean-zero unit-variance obstruction beyond the Rademacher bound: there exists a
6-state equiprobable triple with mean `0` and second moment (variance) `1` in each coordinate whose
expected maximum equals `√(3 / 2) > (1 + √2) / 2` (ruling out any unit-ball Rademacher
representation by `rademacher_max_three_le`). Note: despite the identifier name, this compared
existential statement asserts only the coordinate means, second moments, expected maximum, and
strict gap; joint sign symmetry (negation pairing of the six rows) is a property of the explicit
proof witness in `ThreeVectorRademacher/Basic.lean` and is not an explicit conjunct of the theorem
type. -/
theorem non_rademacher_symmetric_obstruction :
    ∃ Z : Fin 6 → Fin 3 → ℝ,
      (∀ j : Fin 3, ((1 : ℝ) / 6) * ∑ ω : Fin 6, Z ω j = 0) ∧
      (∀ j : Fin 3, ((1 : ℝ) / 6) * ∑ ω : Fin 6, (Z ω j) ^ 2 = 1) ∧
      ((1 : ℝ) / 6) * ∑ ω : Fin 6, max (max (Z ω 0) (Z ω 1)) (Z ω 2) = Real.sqrt (3 / 2) ∧
      (1 + Real.sqrt 2) / 2 < Real.sqrt (3 / 2) := by
  sorry

end ThreeVectorRademacher
