/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVectorRademacher
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Kernel-Checked Hypothesis-Satisfiability Witnesses and Definition Tests (`ThreeVectorRademacher.Sanity`)

Provides:
1. Affirmative and negative tests for all 7 public definitions in `Challenge.lean`
   (`sign`, `IsUnitBall`, `radMaxThree`, `radHinge`, `hybridV1`,
   `hybridV2`, `hybridV3`);
2. Constructive hypothesis-satisfiability witnesses (`∃ ..., True`) for every binder-bearing compared
   theorem in `Challenge.lean` (all 6 binder-bearing theorems of the 7 compared theorems;
   `non_rademacher_symmetric_obstruction` is a zero-leading-binder closed proposition).

Zero `sorry`, zero `native_decide`, standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ThreeVectorRademacher.Sanity

open ThreeVectorRademacher

/-! ## 1. Affirmative & Negative Definition Tests (All 7 Public Definitions) -/

-- 1. sign
theorem sign_pos : sign true = 1 := rfl

theorem sign_neg : sign false ≠ 1 := by
  simp [sign]
  norm_num

-- 2. IsUnitBall
theorem isUnitBall_pos : IsUnitBall (fun _ : Fin 1 => (1 : ℝ)) := by
  simp [IsUnitBall]

theorem isUnitBall_neg : ¬ IsUnitBall (fun _ : Fin 1 => (2 : ℝ)) := by
  simp [IsUnitBall]

-- 3. radMaxThree
theorem radMaxThree_pos :
    radMaxThree (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) = 1 := by
  unfold radMaxThree
  have hsum :
      (∑ ε : Fin 1 → Bool,
        max (max (∑ i : Fin 1, sign (ε i) * (1 : ℝ)) (∑ i : Fin 1, sign (ε i) * (-1 : ℝ)))
            (∑ i : Fin 1, sign (ε i) * (0 : ℝ))) = 2 := by
    rw [← (Fin.consEquiv (fun _ : Fin 1 => Bool)).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, sign]
    norm_num
  rw [hsum]
  norm_num

theorem radMaxThree_neg :
    radMaxThree (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) ≠ 0 := by
  rw [radMaxThree_pos]
  norm_num

-- 4. radHinge
theorem radHinge_pos :
    radHinge (fun _ : Fin 1 => (0 : ℝ)) = 0 := by
  unfold radHinge
  have hpos : 0 ≤ 2 - Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hmax : max ((0 : ℝ) - (2 - Real.sqrt 2)) 0 = 0 := max_eq_right (by linarith)
  simp only [mul_zero, Finset.sum_const_zero, hmax, Finset.sum_const_zero, mul_zero]

theorem radHinge_neg :
    radHinge (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
  unfold radHinge
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hgt : 1 < Real.sqrt 2 := by nlinarith
  have hlt2 : Real.sqrt 2 < 2 := by nlinarith
  have hsum :
      (∑ ε : Fin 1 → Bool, max ((∑ i : Fin 1, sign (ε i) * (1 : ℝ)) - (2 - Real.sqrt 2)) 0) =
        Real.sqrt 2 - 1 := by
    rw [← (Fin.consEquiv (fun _ : Fin 1 => Bool)).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, sign]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - (2 - Real.sqrt 2)),
        max_eq_right (by linarith : (-1 : ℝ) - (2 - Real.sqrt 2) ≤ 0)]
    ring
  rw [hsum]
  linarith

-- 5. hybridV1
theorem hybridV1_pos : hybridV1 3 2 = 0 := by
  simp [hybridV1]

theorem hybridV1_neg : hybridV1 3 0 ≠ 0 := by
  simp [hybridV1]

-- 6. hybridV2
theorem hybridV2_pos : hybridV2 3 2 = 0 := by
  simp [hybridV2]

theorem hybridV2_neg : hybridV2 3 1 ≠ hybridV1 3 1 := by
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 :=
    div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  rw [show hybridV2 3 1 = -(1 / Real.sqrt 2) by simp [hybridV2],
    show hybridV1 3 1 = 1 / Real.sqrt 2 by simp [hybridV1]]
  intro h
  linarith

-- 7. hybridV3
theorem hybridV3_pos : hybridV3 2 0 = -1 := by
  simp [hybridV3]

theorem hybridV3_neg : hybridV3 2 1 ≠ -1 := by
  simp [hybridV3]

/-! ## 2. Hypothesis-Satisfiability Witnesses for All 6 Binder-Bearing Compared Theorems -/

-- [C01] rademacher_max_three_le
theorem rademacher_max_three_le_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (v₁ v₂ v₃ : Fin n → ℝ)
      (_ : IsUnitBall v₁) (_ : IsUnitBall v₂) (_ : IsUnitBall v₃), True :=
  ⟨1, le_rfl, fun _ => 1, fun _ => -1, fun _ => 0,
    isUnitBall_pos, by simp [IsUnitBall], by simp [IsUnitBall], trivial⟩

-- [C02] rademacher_hinge_le
theorem rademacher_hinge_le_nonvacuous :
    ∃ (n : ℕ) (v : Fin n → ℝ) (_ : IsUnitBall v), True :=
  ⟨1, fun _ => 1, isUnitBall_pos, trivial⟩

-- [C03] rademacher_max_three_sharp_all_n
theorem rademacher_max_three_sharp_all_n_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

-- [C04] rademacher_max_three_n2_exact
theorem rademacher_max_three_n2_exact_nonvacuous :
    ∃ (v₁ v₂ v₃ : Fin 2 → ℝ)
      (_ : IsUnitBall v₁) (_ : IsUnitBall v₂) (_ : IsUnitBall v₃), True :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0,
    by simp [IsUnitBall], by simp [IsUnitBall], by simp [IsUnitBall], trivial⟩

-- [C05] strict_necessity_unit_ball
theorem strict_necessity_unit_ball_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (R : ℝ) (_ : (1 + Real.sqrt 2) / 2 < R), True := by
  refine ⟨1, le_rfl, 2, ?_, trivial⟩
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

-- [C07] rademacher_max_three_sharp_hybrid
theorem rademacher_max_three_sharp_hybrid_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

end ThreeVectorRademacher.Sanity
