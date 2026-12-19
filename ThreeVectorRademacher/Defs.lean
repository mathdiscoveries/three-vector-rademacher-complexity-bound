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
# Public Definitions (`ThreeVectorRademacher.Defs`)

Tactic-free public definitions matching `Challenge.lean` verbatim:
- `sign`: maps `Bool` to `±1` in `ℝ`.
- `IsUnitBall`: closed Euclidean unit ball `∑ i, (v i)^2 ≤ 1`.
- `radMaxThree`: three-vector finite-class Rademacher complexity.
- `radHinge`: single-vector shifted Rademacher hinge at `t* = 2 - √2`.
- `hybridV1`, `hybridV2`, `hybridV3`: the named sharpness witness vectors in `ℝⁿ`.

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

end ThreeVectorRademacher
