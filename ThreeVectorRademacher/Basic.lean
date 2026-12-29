/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVectorRademacher.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SplitIfs

/-!
# Pure-Kernel Proofs for `ThreeVectorRademacher`

Proves all 7 compared theorems declared in `Challenge.lean`:
1. `rademacher_max_three_le`: sharp `(1 + √2) / 2` bound for three unit-ball vectors (`n ≥ 1`).
2. `rademacher_hinge_le`: sharp single-vector shifted-hinge bound
   `E_ε[(⟨ε, v⟩ - (2 - √2))₊] ≤ (√2 - 1) / 2` on the unit ball.
3. `rademacher_max_three_sharp_all_n`: universal exact attainment `(1 + √2) / 2` for all `n ≥ 2`.
4. `rademacher_max_three_n2_exact`: direct complete proof in dimension `n = 2`.
5. `strict_necessity_unit_ball`: failure of the `(1 + √2) / 2` bound for every `n ≥ 1` and radius
   `R > (1 + √2) / 2` (vectors of squared norms `R²`, `R²`, and `0`).
6. `non_rademacher_symmetric_obstruction`: 6-state equiprobable mean-zero unit-variance triple
   achieving expected maximum `√(3 / 2) > (1 + √2) / 2` (joint sign symmetry holds for the
   displayed 6-row proof witness below and is not an explicit conjunct of the compared statement).
7. `rademacher_max_three_sharp_hybrid`: the named vectors `hybridV1 n`, `hybridV2 n`, `hybridV3 n`
   lie in the unit ball and attain `(1 + √2) / 2` for every `n ≥ 2`.

Zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ThreeVectorRademacher

/-! ## 1. Lossless Hinge Decoupling -/

private theorem max3_le_hinge (t x₁ x₂ x₃ : ℝ) :
    max (max x₁ x₂) x₃ ≤ t + max (x₁ - t) 0 + max (x₂ - t) 0 + max (x₃ - t) 0 := by
  have a1 := le_max_left (x₁ - t) 0
  have a2 := le_max_left (x₂ - t) 0
  have a3 := le_max_left (x₃ - t) 0
  have b1 := le_max_right (x₁ - t) 0
  have b2 := le_max_right (x₂ - t) 0
  have b3 := le_max_right (x₃ - t) 0
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

private theorem radMaxThree_le_hinge_sum {n : ℕ} (v₁ v₂ v₃ : Fin n → ℝ) :
    radMaxThree v₁ v₂ v₃ ≤
      (2 - Real.sqrt 2) + radHinge v₁ + radHinge v₂ + radHinge v₃ := by
  set t : ℝ := 2 - Real.sqrt 2 with ht
  have hp : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
  have hsum :
      (∑ ε : Fin n → Bool,
        max (max (∑ i : Fin n, sign (ε i) * v₁ i) (∑ i : Fin n, sign (ε i) * v₂ i))
            (∑ i : Fin n, sign (ε i) * v₃ i)) ≤
      ∑ ε : Fin n → Bool,
        (t + max ((∑ i : Fin n, sign (ε i) * v₁ i) - t) 0 +
          max ((∑ i : Fin n, sign (ε i) * v₂ i) - t) 0 +
          max ((∑ i : Fin n, sign (ε i) * v₃ i) - t) 0) :=
    Finset.sum_le_sum (fun ε _ => max3_le_hinge t _ _ _)
  have hconst : (∑ _ε : Fin n → Bool, t) = (2 : ℝ) ^ n * t := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
  have hsplit :
      (∑ ε : Fin n → Bool,
        (t + max ((∑ i : Fin n, sign (ε i) * v₁ i) - t) 0 +
          max ((∑ i : Fin n, sign (ε i) * v₂ i) - t) 0 +
          max ((∑ i : Fin n, sign (ε i) * v₃ i) - t) 0)) =
      (2 : ℝ) ^ n * t +
        (∑ ε : Fin n → Bool, max ((∑ i : Fin n, sign (ε i) * v₁ i) - t) 0) +
        (∑ ε : Fin n → Bool, max ((∑ i : Fin n, sign (ε i) * v₂ i) - t) 0) +
        (∑ ε : Fin n → Bool, max ((∑ i : Fin n, sign (ε i) * v₃ i) - t) 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hconst]
  unfold radMaxThree radHinge
  rw [← ht]
  have h2 : (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * t) = t := by
    field_simp
  calc (1 / (2 : ℝ) ^ n) *
        (∑ ε : Fin n → Bool,
          max (max (∑ i : Fin n, sign (ε i) * v₁ i) (∑ i : Fin n, sign (ε i) * v₂ i))
              (∑ i : Fin n, sign (ε i) * v₃ i))
      ≤ (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * t +
          (∑ ε : Fin n → Bool, max ((∑ i : Fin n, sign (ε i) * v₁ i) - t) 0) +
          (∑ ε : Fin n → Bool, max ((∑ i : Fin n, sign (ε i) * v₂ i) - t) 0) +
          (∑ ε : Fin n → Bool, max ((∑ i : Fin n, sign (ε i) * v₃ i) - t) 0)) := by
        rw [← hsplit]; exact mul_le_mul_of_nonneg_left hsum hp.le
    _ = _ := by rw [mul_add, mul_add, mul_add, h2]

private theorem hinge_threshold_identity :
    (2 - Real.sqrt 2) + 3 * ((Real.sqrt 2 - 1) / 2) = (1 + Real.sqrt 2) / 2 := by
  ring

/-! ## 2. Boolean-Cube Averages and Exact Rademacher Moments -/

private noncomputable def cubeAvg {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, f ε

private noncomputable def rsum {n : ℕ} (ε : Fin n → Bool) (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, sign (ε i) * v i

private theorem cubeAvg_const_eq {n : ℕ} (c : ℝ) : cubeAvg (fun _ : Fin n → Bool => c) = c := by
  unfold cubeAvg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

private theorem cubeAvg_add_eq {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    cubeAvg (fun ε => f ε + g ε) = cubeAvg f + cubeAvg g := by
  unfold cubeAvg
  rw [Finset.sum_add_distrib, mul_add]

private theorem cubeAvg_mul_eq {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    cubeAvg (fun ε => c * f ε) = c * cubeAvg f := by
  unfold cubeAvg
  rw [← Finset.mul_sum]
  ring

private theorem sum_cube_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    (∑ ε : Fin (n + 1) → Bool, f ε) =
      (∑ ε : Fin n → Bool, f (Fin.cons true ε)) +
        (∑ ε : Fin n → Bool, f (Fin.cons false ε)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

private theorem cubeAvg_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    cubeAvg f =
      cubeAvg (fun ε : Fin n → Bool => (f (Fin.cons true ε) + f (Fin.cons false ε)) / 2) := by
  unfold cubeAvg
  rw [sum_cube_succ, ← Finset.sum_div, Finset.sum_add_distrib, pow_succ]
  ring

private theorem rsum_cons {n : ℕ} (b : Bool) (ε : Fin n → Bool) (w : Fin (n + 1) → ℝ) :
    rsum (Fin.cons b ε : Fin (n + 1) → Bool) w = sign b * w 0 + rsum ε (Fin.tail w) := by
  unfold rsum
  rw [Fin.sum_univ_succ]
  simp [Fin.tail]

private theorem cubeAvg_rsum_succ {n : ℕ} (g : ℝ → ℝ) (w : Fin (n + 1) → ℝ) :
    cubeAvg (fun ε : Fin (n + 1) → Bool => g (rsum ε w)) =
      cubeAvg (fun ε : Fin n → Bool =>
        (g (w 0 + rsum ε (Fin.tail w)) + g (-w 0 + rsum ε (Fin.tail w))) / 2) := by
  rw [cubeAvg_succ]
  congr 1
  funext ε
  rw [rsum_cons, rsum_cons]
  simp [sign]

private theorem sum_tail_pow {n : ℕ} (w : Fin (n + 1) → ℝ) (m : ℕ) :
    ∑ i : Fin (n + 1), (w i) ^ m = (w 0) ^ m + ∑ i : Fin n, (Fin.tail w i) ^ m := by
  rw [Fin.sum_univ_succ]
  rfl

private theorem cubeAvg_rsum_sq {n : ℕ} (w : Fin n → ℝ) :
    cubeAvg (fun ε => (rsum ε w) ^ 2) = ∑ i : Fin n, (w i) ^ 2 := by
  induction n with
  | zero => simp [cubeAvg, rsum]
  | succ n ih =>
    rw [cubeAvg_rsum_succ (fun x => x ^ 2) w]
    have h : ∀ ε : Fin n → Bool,
        ((w 0 + rsum ε (Fin.tail w)) ^ 2 + (-w 0 + rsum ε (Fin.tail w)) ^ 2) / 2 =
          (w 0) ^ 2 + (rsum ε (Fin.tail w)) ^ 2 := fun ε => by ring
    simp only [h]
    rw [cubeAvg_add_eq (fun _ => (w 0) ^ 2) (fun ε => (rsum ε (Fin.tail w)) ^ 2),
      cubeAvg_const_eq, ih, sum_tail_pow]

private theorem cubeAvg_rsum_pow_four {n : ℕ} (w : Fin n → ℝ) :
    cubeAvg (fun ε => (rsum ε w) ^ 4) =
      3 * (∑ i : Fin n, (w i) ^ 2) ^ 2 - 2 * ∑ i : Fin n, (w i) ^ 4 := by
  induction n with
  | zero => simp [cubeAvg, rsum]
  | succ n ih =>
    rw [cubeAvg_rsum_succ (fun x => x ^ 4) w]
    have h : ∀ ε : Fin n → Bool,
        ((w 0 + rsum ε (Fin.tail w)) ^ 4 + (-w 0 + rsum ε (Fin.tail w)) ^ 4) / 2 =
          ((w 0) ^ 4 + 6 * (w 0) ^ 2 * (rsum ε (Fin.tail w)) ^ 2) +
            (rsum ε (Fin.tail w)) ^ 4 := fun ε => by ring
    simp only [h]
    rw [cubeAvg_add_eq (fun ε => (w 0) ^ 4 + 6 * (w 0) ^ 2 * (rsum ε (Fin.tail w)) ^ 2)
        (fun ε => (rsum ε (Fin.tail w)) ^ 4),
      cubeAvg_add_eq (fun _ => (w 0) ^ 4)
        (fun ε => 6 * (w 0) ^ 2 * (rsum ε (Fin.tail w)) ^ 2),
      cubeAvg_const_eq,
      cubeAvg_mul_eq (6 * (w 0) ^ 2) (fun ε => (rsum ε (Fin.tail w)) ^ 2),
      cubeAvg_rsum_sq, ih, sum_tail_pow w 2, sum_tail_pow w 4]
    ring

private theorem cubeAvg_rsum_pow_six_le {n : ℕ} (w : Fin n → ℝ) :
    cubeAvg (fun ε => (rsum ε w) ^ 6) ≤ 15 * (∑ i : Fin n, (w i) ^ 2) ^ 3 := by
  induction n with
  | zero => simp [cubeAvg, rsum]
  | succ n ih =>
    rw [cubeAvg_rsum_succ (fun x => x ^ 6) w]
    have h : ∀ ε : Fin n → Bool,
        ((w 0 + rsum ε (Fin.tail w)) ^ 6 + (-w 0 + rsum ε (Fin.tail w)) ^ 6) / 2 =
          (((w 0) ^ 6 + 15 * (w 0) ^ 4 * (rsum ε (Fin.tail w)) ^ 2) +
            15 * (w 0) ^ 2 * (rsum ε (Fin.tail w)) ^ 4) +
            (rsum ε (Fin.tail w)) ^ 6 := fun ε => by ring
    simp only [h]
    rw [cubeAvg_add_eq
        (fun ε => ((w 0) ^ 6 + 15 * (w 0) ^ 4 * (rsum ε (Fin.tail w)) ^ 2) +
          15 * (w 0) ^ 2 * (rsum ε (Fin.tail w)) ^ 4)
        (fun ε => (rsum ε (Fin.tail w)) ^ 6),
      cubeAvg_add_eq (fun ε => (w 0) ^ 6 + 15 * (w 0) ^ 4 * (rsum ε (Fin.tail w)) ^ 2)
        (fun ε => 15 * (w 0) ^ 2 * (rsum ε (Fin.tail w)) ^ 4),
      cubeAvg_add_eq (fun _ => (w 0) ^ 6)
        (fun ε => 15 * (w 0) ^ 4 * (rsum ε (Fin.tail w)) ^ 2),
      cubeAvg_const_eq,
      cubeAvg_mul_eq (15 * (w 0) ^ 4) (fun ε => (rsum ε (Fin.tail w)) ^ 2),
      cubeAvg_mul_eq (15 * (w 0) ^ 2) (fun ε => (rsum ε (Fin.tail w)) ^ 4),
      cubeAvg_rsum_sq, cubeAvg_rsum_pow_four, sum_tail_pow w 2]
    have h6 := ih (Fin.tail w)
    set S := ∑ i : Fin n, (Fin.tail w i) ^ 2
    set Q := ∑ i : Fin n, (Fin.tail w i) ^ 4
    have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => by positivity)
    have ha2 : 0 ≤ (w 0) ^ 2 := sq_nonneg _
    have ha4 : 0 ≤ (w 0) ^ 4 := by positivity
    have ha6 : 0 ≤ (w 0) ^ 6 := by positivity
    nlinarith [mul_nonneg ha2 hQ, mul_nonneg ha4 hS, mul_nonneg ha2 (mul_nonneg hS hS)]

private lemma cubeAvg_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (h : ∀ ε, f ε ≤ g ε) :
    cubeAvg f ≤ cubeAvg g := by
  unfold cubeAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => h ε) (by positivity)

private lemma cubeAvg_affine {n : ℕ} (c B : ℝ) (g : (Fin n → Bool) → ℝ) :
    cubeAvg (fun ε => c + B * g ε) = c + B * cubeAvg g := by
  have h := cubeAvg_const_eq (n := n) c
  unfold cubeAvg at *
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, h]
  ring

private lemma cubeAvg_poly {n : ℕ} (B C D : ℝ) (g : (Fin n → Bool) → ℝ) :
    cubeAvg (fun ε => B * g ε ^ 2 - C * g ε ^ 4 + D * g ε ^ 6) =
      B * cubeAvg (fun ε => g ε ^ 2) - C * cubeAvg (fun ε => g ε ^ 4) +
        D * cubeAvg (fun ε => g ε ^ 6) := by
  unfold cubeAvg
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

/-! ## 3. Four-Point Orbit Symmetrization and Peaked-Regime Majorants -/

private noncomputable def psiHinge (a y : ℝ) : ℝ :=
  (max (a + y - (2 - Real.sqrt 2)) 0 + max (a - y - (2 - Real.sqrt 2)) 0 +
    max (-a + y - (2 - Real.sqrt 2)) 0 + max (-a - y - (2 - Real.sqrt 2)) 0) / 4

private def BranchOK (a A B : ℝ) : Prop :=
  0 ≤ A ∧ (a - (2 - Real.sqrt 2)) / 2 ≤ A ∧
    1 ≤ 64 * B * (A - (a - (2 - Real.sqrt 2)) / 4) ∧
    1 ≤ 16 * B * (A + (2 - Real.sqrt 2) / 2)

private theorem psiHinge_le_of_branchOK (a A B : ℝ) (ha : 0 ≤ a) (hB : 0 < B)
    (h : BranchOK a A B) (y : ℝ) :
    psiHinge a y ≤ A + B * y ^ 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsn := Real.sqrt_nonneg 2
  have ht : 0 < 2 - Real.sqrt 2 := by nlinarith
  set t := 2 - Real.sqrt 2 with htdef
  have f3p : (a + y - t) / 4 ≤ A + B * y ^ 2 := by
    nlinarith [sq_nonneg (8 * B * y - 1)]
  have f3m : (a - y - t) / 4 ≤ A + B * y ^ 2 := by
    nlinarith [sq_nonneg (8 * B * y + 1)]
  have f4p : (y - t) / 2 ≤ A + B * y ^ 2 := by
    nlinarith [sq_nonneg (4 * B * y - 1)]
  have f4m : (-y - t) / 2 ≤ A + B * y ^ 2 := by
    nlinarith [sq_nonneg (4 * B * y + 1)]
  have hBy : 0 ≤ B * y ^ 2 := by positivity
  unfold psiHinge
  rw [← htdef]
  simp only [max_def]
  split_ifs <;> linarith

private theorem sqrt_two_bounds :
    Real.sqrt 2 ^ 2 = 2 ∧ 14142 / 10000 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 14143 / 10000 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 2
  refine ⟨hs2, ?_, ?_⟩ <;> nlinarith

private theorem branchOK_of_scaled (a m β : ℝ) (hm : 0 < m)
    (h0 : 0 ≤ m * ((Real.sqrt 2 - 1) / 2) + β * (a ^ 2 - 1))
    (h1 : m * (a - (2 - Real.sqrt 2)) / 2 ≤ m * ((Real.sqrt 2 - 1) / 2) + β * (a ^ 2 - 1))
    (h2 : m ^ 2 ≤ 64 * β * (m * ((Real.sqrt 2 - 1) / 2) + β * (a ^ 2 - 1)) -
      16 * β * m * (a - (2 - Real.sqrt 2)))
    (h3 : m ^ 2 ≤ 16 * β * (m * ((Real.sqrt 2 - 1) / 2) + β * (a ^ 2 - 1)) +
      8 * β * m * (2 - Real.sqrt 2)) :
    BranchOK a ((Real.sqrt 2 - 1) / 2 + β / m * (a ^ 2 - 1)) (β / m) := by
  have hm' : m ≠ 0 := hm.ne'
  have hm2 : 0 < m ^ 2 := by positivity
  have hA : (Real.sqrt 2 - 1) / 2 + β / m * (a ^ 2 - 1) =
      (m * ((Real.sqrt 2 - 1) / 2) + β * (a ^ 2 - 1)) / m := by
    field_simp
  rw [hA]
  refine ⟨div_nonneg h0 hm.le, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hm]; linarith
  · have e : 64 * (β / m) * ((m * ((Real.sqrt 2 - 1) / 2) + β * (a ^ 2 - 1)) / m -
        (a - (2 - Real.sqrt 2)) / 4) =
        (64 * β * (m * ((Real.sqrt 2 - 1) / 2) + β * (a ^ 2 - 1)) -
          16 * β * m * (a - (2 - Real.sqrt 2))) / m ^ 2 := by
      field_simp
      ring
    rw [e, le_div_iff₀ hm2]; linarith
  · have e : 16 * (β / m) * ((m * ((Real.sqrt 2 - 1) / 2) + β * (a ^ 2 - 1)) / m +
        (2 - Real.sqrt 2) / 2) =
        (16 * β * (m * ((Real.sqrt 2 - 1) / 2) + β * (a ^ 2 - 1)) +
          8 * β * m * (2 - Real.sqrt 2)) / m ^ 2 := by
      field_simp
      ring
    rw [e, le_div_iff₀ hm2]; linarith

private theorem branchOK_low (a : ℝ) (ha : 3 / 10 ≤ a) (ha' : a ≤ 31 / 50) :
    BranchOK a ((Real.sqrt 2 - 1) / 2 + 3 / (16 * (a + (2 - Real.sqrt 2))) * (a ^ 2 - 1))
      (3 / (16 * (a + (2 - Real.sqrt 2)))) := by
  obtain ⟨hs2, hsl, hsu⟩ := sqrt_two_bounds
  have hm : 0 < 16 * (a + (2 - Real.sqrt 2)) := by linarith
  have p1 := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hsl)
  have p2 := mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hsl)
  have p3 := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hsu)
  have p4 := mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hsu)
  have p5 := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha')
  apply branchOK_of_scaled a _ 3 hm
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

private theorem branchOK_mid (a : ℝ) (ha : 61 / 100 ≤ a) (ha' : a ≤ 21 / 25) :
    BranchOK a ((Real.sqrt 2 - 1) / 2 + 1 / (8 * Real.sqrt (1 - a ^ 2)) * (a ^ 2 - 1))
      (1 / (8 * Real.sqrt (1 - a ^ 2))) := by
  obtain ⟨hs2, hsl, hsu⟩ := sqrt_two_bounds
  have hpos : 0 < 1 - a ^ 2 := by nlinarith
  have hr0 : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.mpr hpos
  have hr2 : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hpos.le
  set r := Real.sqrt (1 - a ^ 2) with hr
  have hr45 : r ≤ 4 / 5 := by
    have h := Real.sqrt_le_sqrt (show 1 - a ^ 2 ≤ (4 / 5) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hr4a : r ≤ 4 - 4 * a := by
    have h := Real.sqrt_le_sqrt (show 1 - a ^ 2 ≤ (4 - 4 * a) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at h
  have har : a + r ≤ Real.sqrt 2 := by
    have h := Real.sqrt_le_sqrt (show (a + r) ^ 2 ≤ 2 by nlinarith [sq_nonneg (a - r)])
    rwa [Real.sqrt_sq (by linarith)] at h
  have hm : 0 < 8 * r := by linarith
  have q0 := mul_nonneg hr0.le (show 0 ≤ 4 * Real.sqrt 2 - 4 - r by linarith)
  have q1 := mul_nonneg hr0.le (show 0 ≤ 4 - r - 4 * a by linarith)
  have q2 := mul_nonneg hr0.le (show 0 ≤ Real.sqrt 2 - a - r by linarith)
  have q3 := mul_nonneg hr0.le (show 0 ≤ 4 - 5 * r by linarith)
  apply branchOK_of_scaled a _ 1 hm
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

private theorem branchOK_high (a : ℝ) (ha : 41 / 50 ≤ a) (ha' : a ≤ 1) :
    BranchOK a ((Real.sqrt 2 - 1) / 2 + 1 / (16 * (a - (2 - Real.sqrt 2))) * (a ^ 2 - 1))
      (1 / (16 * (a - (2 - Real.sqrt 2)))) := by
  obtain ⟨hs2, hsl, hsu⟩ := sqrt_two_bounds
  have hm : 0 < 16 * (a - (2 - Real.sqrt 2)) := by linarith
  have f := mul_nonneg (sub_nonneg.2 ha') (show 0 ≤ 7 * a - 17 + 8 * Real.sqrt 2 by linarith)
  have p1 := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hsl)
  have p2 := mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hsl)
  have p3 := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hsu)
  have p4 := mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hsu)
  have p5 := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha')
  apply branchOK_of_scaled a _ 1 hm
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

private def negCube {n : ℕ} (ε : Fin n → Bool) : Fin n → Bool := fun i => !ε i

private def flipCube {n : ℕ} (k : Fin n) (ε : Fin n → Bool) : Fin n → Bool :=
  Function.update ε k (!ε k)

private theorem negCube_invol {n : ℕ} : Function.Involutive (negCube (n := n)) :=
  fun ε => funext fun i => by simp [negCube]

private theorem flipCube_invol {n : ℕ} (k : Fin n) : Function.Involutive (flipCube k) := by
  intro ε
  funext i
  by_cases hi : i = k
  · subst hi; simp [flipCube]
  · simp [flipCube, Function.update_of_ne hi]

private theorem sum_comp_invol {n : ℕ} (φ : (Fin n → Bool) → (Fin n → Bool))
    (hφ : Function.Involutive φ) (f : (Fin n → Bool) → ℝ) :
    ∑ ε, f (φ ε) = ∑ ε, f ε :=
  Equiv.sum_comp (Function.Involutive.toPerm φ hφ) f

private theorem sign_bnot (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

private theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> simp [sign]

private theorem rsum_negCube {n : ℕ} (ε : Fin n → Bool) (w : Fin n → ℝ) :
    rsum (negCube ε) w = -rsum ε w := by
  unfold rsum negCube
  simp only [sign_bnot, neg_mul, Finset.sum_neg_distrib]

private theorem sign_negCube {n : ℕ} (ε : Fin n → Bool) (k : Fin n) :
    sign (negCube ε k) = -sign (ε k) :=
  sign_bnot (ε k)

private theorem sign_flipCube {n : ℕ} (ε : Fin n → Bool) (k : Fin n) :
    sign (flipCube k ε k) = -sign (ε k) := by
  simp [flipCube, sign_bnot]

private theorem rsum_flipCube_update {n : ℕ} (ε : Fin n → Bool) (k : Fin n) (v : Fin n → ℝ) :
    rsum (flipCube k ε) (Function.update v k 0) = rsum ε (Function.update v k 0) := by
  unfold rsum
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i = k
  · subst hi; simp
  · simp [flipCube, Function.update_of_ne hi]

private theorem rsum_split {n : ℕ} (v : Fin n → ℝ) (k : Fin n) (ε : Fin n → Bool) :
    rsum ε v = sign (ε k) * v k + rsum ε (Function.update v k 0) := by
  unfold rsum
  have h : ∀ i, sign (ε i) * v i =
      sign (ε i) * Function.update v k 0 i + if i = k then sign (ε k) * v k else 0 := by
    intro i
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

private theorem four_hinge_eq_psi (s a y : ℝ) (hs : s = 1 ∨ s = -1) :
    max (s * a + y - (2 - Real.sqrt 2)) 0 + max (-s * a + y - (2 - Real.sqrt 2)) 0 +
        max (-s * a + -y - (2 - Real.sqrt 2)) 0 + max (s * a + -y - (2 - Real.sqrt 2)) 0 =
      4 * psiHinge |a| y := by
  unfold psiHinge
  rcases hs with rfl | rfl <;> rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> ring_nf

private theorem radHinge_eq_cubeAvg_sym {n : ℕ} (v : Fin n → ℝ) :
    radHinge v = cubeAvg (fun ε => psiHinge 0 (rsum ε v)) := by
  have hR : radHinge v = cubeAvg (fun ε => max (rsum ε v - (2 - Real.sqrt 2)) 0) := rfl
  rw [hR]
  unfold cubeAvg
  congr 1
  have hneg : ∑ ε : Fin n → Bool, max (-rsum ε v - (2 - Real.sqrt 2)) 0 =
      ∑ ε : Fin n → Bool, max (rsum ε v - (2 - Real.sqrt 2)) 0 := by
    rw [← sum_comp_invol _ negCube_invol (fun ε => max (rsum ε v - (2 - Real.sqrt 2)) 0)]
    simp only [rsum_negCube]
  have hpt : ∀ ε : Fin n → Bool, psiHinge 0 (rsum ε v) =
      (max (rsum ε v - (2 - Real.sqrt 2)) 0 + max (-rsum ε v - (2 - Real.sqrt 2)) 0) / 2 := by
    intro ε
    unfold psiHinge
    simp only [zero_add, zero_sub, neg_zero]
    ring
  simp only [hpt]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hneg]
  ring

private theorem radHinge_eq_cubeAvg_psi {n : ℕ} (v : Fin n → ℝ) (k : Fin n) :
    radHinge v =
      cubeAvg (fun ε => psiHinge |v k| (rsum ε (Function.update v k 0))) := by
  have hR : radHinge v = cubeAvg (fun ε => max (rsum ε v - (2 - Real.sqrt 2)) 0) := rfl
  rw [hR]
  unfold cubeAvg
  congr 1
  let F : (Fin n → Bool) → ℝ := fun ε =>
    max (sign (ε k) * v k + rsum ε (Function.update v k 0) - (2 - Real.sqrt 2)) 0
  have hsplit : ∀ ε, max (rsum ε v - (2 - Real.sqrt 2)) 0 = F ε := by
    intro ε
    simp only [F]
    rw [rsum_split v k ε]
  have e1 : ∑ ε, F (flipCube k ε) = ∑ ε, F ε := sum_comp_invol _ (flipCube_invol k) F
  have e2 : ∑ ε, F (negCube ε) = ∑ ε, F ε := sum_comp_invol _ negCube_invol F
  have e3 : ∑ ε, F (flipCube k (negCube ε)) = ∑ ε, F ε := by
    rw [sum_comp_invol _ negCube_invol (fun ε => F (flipCube k ε)), e1]
  have key : ∀ ε, F ε + F (flipCube k ε) + F (negCube ε) + F (flipCube k (negCube ε)) =
      4 * psiHinge |v k| (rsum ε (Function.update v k 0)) := by
    intro ε
    simp only [F, sign_flipCube, sign_negCube, rsum_negCube, rsum_flipCube_update, neg_neg]
    exact four_hinge_eq_psi _ _ _ (sign_cases _)
  calc ∑ ε, max (rsum ε v - (2 - Real.sqrt 2)) 0 = ∑ ε, F ε :=
        Finset.sum_congr rfl (fun ε _ => hsplit ε)
    _ = (∑ ε, F ε + ∑ ε, F (flipCube k ε) + ∑ ε, F (negCube ε) +
          ∑ ε, F (flipCube k (negCube ε))) / 4 := by
        rw [e1, e2, e3]; ring
    _ = ∑ ε, (F ε + F (flipCube k ε) + F (negCube ε) + F (flipCube k (negCube ε))) / 4 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
    _ = ∑ ε, psiHinge |v k| (rsum ε (Function.update v k 0)) :=
        Finset.sum_congr rfl (fun ε _ => by rw [key]; ring)

/-! ## 4. Spread and Peaked Regimes for the Shifted-Hinge Theorem -/

private lemma sqrt_two_le_14143 : Real.sqrt 2 ≤ 14143 / 10000 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private lemma sextic_ge_line (x : ℝ) :
    (x - 5857 / 10000) / 2 ≤
      11903 / 50000 * x ^ 2 - 331 / 20000 * x ^ 4 + 113 / 200000 * x ^ 6 := by
  have h :
      11903 / 50000 * x ^ 2 - 331 / 20000 * x ^ 4 + 113 / 200000 * x ^ 6 -
          (x - 5857 / 10000) / 2 =
        113 / 200000 * (x ^ 3 - 1900 / 113 * x + 2320 / 113) ^ 2 +
          49 / 20000 * (x ^ 2 - 232 / 49 * x + 228 / 49) ^ 2 +
          166951 / 276850000 * (x - 271380 / 166951) ^ 2 + 175031 / 3339020000 := by
    ring
  have h1 := sq_nonneg (x ^ 3 - 1900 / 113 * x + 2320 / 113)
  have h2 := sq_nonneg (x ^ 2 - 232 / 49 * x + 228 / 49)
  have h3 := sq_nonneg (x - 271380 / 166951)
  nlinarith

private lemma sextic_nonneg (x : ℝ) :
    0 ≤ 11903 / 50000 * x ^ 2 - 331 / 20000 * x ^ 4 + 113 / 200000 * x ^ 6 := by
  have h :
      11903 / 50000 * x ^ 2 - 331 / 20000 * x ^ 4 + 113 / 200000 * x ^ 6 =
        113 / 200000 * (x ^ 2 * (x ^ 2 - 1655 / 113) ^ 2) +
          2641131 / 22600000 * x ^ 2 := by
    ring
  rw [h]
  positivity

private lemma psiHinge_zero_le_sextic (x : ℝ) :
    psiHinge 0 x ≤ 11903 / 50000 * x ^ 2 - 331 / 20000 * x ^ 4 + 113 / 200000 * x ^ 6 := by
  have hs := sqrt_two_le_14143
  have hpos := sextic_nonneg x
  have hl := sextic_ge_line x
  have hr := sextic_ge_line (-x)
  have heven :
      11903 / 50000 * (-x) ^ 2 - 331 / 20000 * (-x) ^ 4 + 113 / 200000 * (-x) ^ 6 =
        11903 / 50000 * x ^ 2 - 331 / 20000 * x ^ 4 + 113 / 200000 * x ^ 6 := by
    ring
  rw [heven] at hr
  unfold psiHinge
  simp only [zero_add, zero_sub, neg_zero]
  set t : ℝ := 2 - Real.sqrt 2 with ht
  have ht0 : 5857 / 10000 ≤ t := by rw [ht]; linarith
  rcases le_total (x - t) 0 with h1 | h1 <;>
  rcases le_total (-x - t) 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; linarith
  · rw [max_eq_right h1, max_eq_left h2]; linarith
  · rw [max_eq_left h1, max_eq_right h2]; linarith
  · rw [max_eq_left h1, max_eq_left h2]; linarith

private lemma spread_scalar (u q m6 : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hq : q ≤ 9 / 100 * u)
    (h6 : m6 ≤ 15 * u ^ 3) :
    11903 / 50000 * u - 331 / 20000 * (3 * u ^ 2 - 2 * q) + 113 / 200000 * m6 ≤
      (Real.sqrt 2 - 1) / 2 := by
  have h2 : (1414 : ℝ) / 1000 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1), mul_nonneg (mul_nonneg hu0 hu0)
    (sub_nonneg.mpr hu1), mul_nonneg hu0 hu0]

private theorem radHinge_le_of_spread {n : ℕ} (v : Fin n → ℝ) (hv : IsUnitBall v)
    (hspread : ∀ i : Fin n, (v i) ^ 2 ≤ 9 / 100) :
    radHinge v ≤ (Real.sqrt 2 - 1) / 2 := by
  have hs0 : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have hq : ∑ i : Fin n, (v i) ^ 4 ≤ 9 / 100 * ∑ i : Fin n, (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hspread i
    have h2 := sq_nonneg (v i)
    nlinarith
  rw [radHinge_eq_cubeAvg_sym]
  refine (cubeAvg_mono (fun ε => psiHinge_zero_le_sextic (rsum ε v))).trans ?_
  rw [cubeAvg_poly, cubeAvg_rsum_sq, cubeAvg_rsum_pow_four]
  exact spread_scalar _ _ _ hs0 hv hq (cubeAvg_rsum_pow_six_le v)

private lemma sum_sq_update_zero {n : ℕ} (v : Fin n → ℝ) (k : Fin n) :
    ∑ i : Fin n, (Function.update v k 0 i) ^ 2 = ∑ i : Fin n, (v i) ^ 2 - (v k) ^ 2 := by
  have h : ∀ i, (Function.update v k 0 i) ^ 2 = (v i) ^ 2 - if i = k then (v k) ^ 2 else 0 := by
    intro i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi, hi]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma psiHinge_le_quad_low (a : ℝ) (ha : 3 / 10 ≤ a) (ha' : a ≤ 31 / 50) (y : ℝ) :
    psiHinge a y ≤
      (Real.sqrt 2 - 1) / 2 + 3 / (16 * (a + (2 - Real.sqrt 2))) * (y ^ 2 + a ^ 2 - 1) := by
  have h2' : Real.sqrt 2 ≤ 1415 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : 0 < 3 / (16 * (a + (2 - Real.sqrt 2))) := by
    apply div_pos (by norm_num); nlinarith
  have h := psiHinge_le_of_branchOK a _ _ (by linarith) hB (branchOK_low a ha ha') y
  linarith [h]

private lemma psiHinge_le_quad_mid (a : ℝ) (ha : 61 / 100 ≤ a) (ha' : a ≤ 21 / 25) (y : ℝ) :
    psiHinge a y ≤
      (Real.sqrt 2 - 1) / 2 + 1 / (8 * Real.sqrt (1 - a ^ 2)) * (y ^ 2 + a ^ 2 - 1) := by
  have hr : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hB : 0 < 1 / (8 * Real.sqrt (1 - a ^ 2)) := by positivity
  have h := psiHinge_le_of_branchOK a _ _ (by linarith) hB (branchOK_mid a ha ha') y
  linarith [h]

private lemma psiHinge_le_quad_high (a : ℝ) (ha : 41 / 50 ≤ a) (ha' : a ≤ 1) (y : ℝ) :
    psiHinge a y ≤
      (Real.sqrt 2 - 1) / 2 + 1 / (16 * (a - (2 - Real.sqrt 2))) * (y ^ 2 + a ^ 2 - 1) := by
  have h2 : (1414 : ℝ) / 1000 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hB : 0 < 1 / (16 * (a - (2 - Real.sqrt 2))) := by
    apply div_pos (by norm_num); nlinarith
  have h := psiHinge_le_of_branchOK a _ _ (by linarith) hB (branchOK_high a ha ha') y
  linarith [h]

private lemma psiHinge_le_quad (a : ℝ) (ha : 3 / 10 ≤ a) (ha1 : a ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, psiHinge a y ≤ (Real.sqrt 2 - 1) / 2 + B * (y ^ 2 + a ^ 2 - 1) := by
  have h2 : (1414 : ℝ) / 1000 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2' : Real.sqrt 2 ≤ 1415 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  by_cases hl : a ≤ 31 / 50
  · refine ⟨_, ?_, psiHinge_le_quad_low a ha hl⟩
    apply div_nonneg (by norm_num); nlinarith
  · by_cases hm : a ≤ 21 / 25
    · refine ⟨_, ?_, psiHinge_le_quad_mid a (by linarith) hm⟩
      apply div_nonneg (by norm_num)
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    · refine ⟨_, ?_, psiHinge_le_quad_high a (by linarith) ha1⟩
      apply div_nonneg (by norm_num); nlinarith

private theorem radHinge_le_of_peak {n : ℕ} (v : Fin n → ℝ) (hv : IsUnitBall v)
    (k : Fin n) (hpeak : 9 / 100 ≤ (v k) ^ 2) :
    radHinge v ≤ (Real.sqrt 2 - 1) / 2 := by
  have hk : (v k) ^ 2 ≤ ∑ i : Fin n, (v i) ^ 2 :=
    Finset.single_le_sum (f := fun i => (v i) ^ 2) (fun i _ => sq_nonneg (v i))
      (Finset.mem_univ k)
  have hv' : ∑ i : Fin n, (v i) ^ 2 ≤ 1 := hv
  have habs : |v k| ^ 2 = (v k) ^ 2 := sq_abs _
  have hpos := abs_nonneg (v k)
  have ha : 3 / 10 ≤ |v k| := by nlinarith
  have ha1 : |v k| ≤ 1 := by nlinarith
  obtain ⟨B, hB0, hB⟩ := psiHinge_le_quad |v k| ha ha1
  rw [radHinge_eq_cubeAvg_psi v k]
  set w := Function.update v k 0
  have hstep : ∀ ε, psiHinge |v k| (rsum ε w) ≤
      ((Real.sqrt 2 - 1) / 2 + B * (|v k| ^ 2 - 1)) + B * (rsum ε w) ^ 2 := by
    intro ε; have := hB (rsum ε w); linarith
  refine (cubeAvg_mono hstep).trans ?_
  rw [cubeAvg_affine, cubeAvg_rsum_sq, sum_sq_update_zero, habs]
  have := mul_le_mul_of_nonneg_left hv' hB0
  nlinarith

/-- Sharp single-vector shifted-hinge theorem: for every `n` and every `v` in the closed
Euclidean unit ball, `E_ε[(⟨ε, v⟩ - (2 - √2))₊] ≤ (√2 - 1) / 2`. -/
theorem rademacher_hinge_le
    (n : ℕ) (v : Fin n → ℝ) (hv : IsUnitBall v) :
    radHinge v ≤ (Real.sqrt 2 - 1) / 2 := by
  by_cases h : ∃ k : Fin n, 9 / 100 ≤ (v k) ^ 2
  · obtain ⟨k, hk⟩ := h
    exact radHinge_le_of_peak v hv k hk
  · push_neg at h
    exact radHinge_le_of_spread v hv (fun i => (h i).le)

/-- Main theorem: for every `n ≥ 1` and every three vectors in the closed Euclidean unit ball,
the three-vector finite-class Rademacher complexity is at most `(1 + √2) / 2`. -/
theorem rademacher_max_three_le
    (n : ℕ) (hn : 1 ≤ n)
    (v₁ v₂ v₃ : Fin n → ℝ)
    (h₁ : IsUnitBall v₁) (h₂ : IsUnitBall v₂) (h₃ : IsUnitBall v₃) :
    radMaxThree v₁ v₂ v₃ ≤ (1 + Real.sqrt 2) / 2 := by
  have _ := hn
  have hdec := radMaxThree_le_hinge_sum v₁ v₂ v₃
  have hid := hinge_threshold_identity
  have b₁ := rademacher_hinge_le n v₁ h₁
  have b₂ := rademacher_hinge_le n v₂ h₂
  have b₃ := rademacher_hinge_le n v₃ h₃
  linarith

/-! ## 5. Universal Sharpness, `n = 2` Direct Proof, Radius Failure Threshold, and Obstruction -/

private lemma sign_true : sign true = 1 := rfl
private lemma sign_false : sign false = -1 := rfl
private lemma cons_one {n : ℕ} (a : Bool) (f : Fin (n + 1) → Bool) :
    (Fin.cons a f : Fin (n + 2) → Bool) 1 = f 0 := rfl

private lemma sum_fin_bool_zero (f : (Fin 0 → Bool) → ℝ) :
    (∑ ε : Fin 0 → Bool, f ε) = f Fin.elim0 := by
  rw [Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

private lemma radMaxThree_append_zero {n : ℕ} (v₁ v₂ v₃ : Fin n → ℝ) :
    radMaxThree (Fin.snoc v₁ 0 : Fin (n + 1) → ℝ)
      (Fin.snoc v₂ 0 : Fin (n + 1) → ℝ)
      (Fin.snoc v₃ 0 : Fin (n + 1) → ℝ) = radMaxThree v₁ v₂ v₃ := by
  unfold radMaxThree
  have hsplit :
      (∑ ε : Fin (n + 1) → Bool,
        max (max (∑ i : Fin (n + 1), sign (ε i) * (Fin.snoc v₁ 0 : Fin (n + 1) → ℝ) i)
                 (∑ i : Fin (n + 1), sign (ε i) * (Fin.snoc v₂ 0 : Fin (n + 1) → ℝ) i))
            (∑ i : Fin (n + 1), sign (ε i) * (Fin.snoc v₃ 0 : Fin (n + 1) → ℝ) i)) =
      2 * (∑ ε : Fin n → Bool,
        max (max (∑ i : Fin n, sign (ε i) * v₁ i)
                 (∑ i : Fin n, sign (ε i) * v₂ i))
            (∑ i : Fin n, sign (ε i) * v₃ i)) := by
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => (Fin.snoc p.2 p.1 : Fin (n + 1) → Bool)
        invFun := fun f => (f (Fin.last n), Fin.init f)
        left_inv := fun p => by
          ext
          · simp
          · simp [Fin.init]
        right_inv := fun f => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp [Fin.init] }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ (b : Bool) (ε : Fin n → Bool) (v : Fin n → ℝ),
        (∑ i : Fin (n + 1),
          sign ((Fin.snoc ε b : Fin (n + 1) → Bool) i) * (Fin.snoc v 0 : Fin (n + 1) → ℝ) i) =
        ∑ i : Fin n, sign (ε i) * v i := by
      intro b ε v
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    simp only [e, Equiv.coe_fn_mk, hinner, Fintype.sum_bool]
    ring
  rw [hsplit, pow_succ]
  ring

private lemma hybridV1_snoc (n : ℕ) (hn : 2 ≤ n) :
    hybridV1 (n + 1) = (Fin.snoc (hybridV1 n) 0 : Fin (n + 1) → ℝ) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last, hybridV1, Fin.val_last]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    simp [h0, h1]
  · intro j
    simp [Fin.snoc_castSucc, hybridV1]

private lemma hybridV2_snoc (n : ℕ) (hn : 2 ≤ n) :
    hybridV2 (n + 1) = (Fin.snoc (hybridV2 n) 0 : Fin (n + 1) → ℝ) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last, hybridV2, Fin.val_last]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    simp [h0, h1]
  · intro j
    simp [Fin.snoc_castSucc, hybridV2]

private lemma hybridV3_snoc (n : ℕ) (hn : 2 ≤ n) :
    hybridV3 (n + 1) = (Fin.snoc (hybridV3 n) 0 : Fin (n + 1) → ℝ) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last, hybridV3, Fin.val_last]
    have h0 : n ≠ 0 := by omega
    simp [h0]
  · intro j
    simp [Fin.snoc_castSucc, hybridV3]

private lemma isUnitBall_snoc_zero {n : ℕ} {v : Fin n → ℝ} (hv : IsUnitBall v) :
    IsUnitBall (Fin.snoc v 0 : Fin (n + 1) → ℝ) := by
  unfold IsUnitBall at *
  simpa [Fin.sum_univ_castSucc] using hv

/-- Universal exact attainment by the named witness: for all `n ≥ 2` the three vectors
`hybridV1 n = (1/√2, 1/√2, 0, …)`, `hybridV2 n = (1/√2, -1/√2, 0, …)` and
`hybridV3 n = (-1, 0, …)` lie in the closed unit ball of `ℝⁿ` and achieve
`radMaxThree = (1 + √2) / 2`. -/
theorem rademacher_max_three_sharp_hybrid (n : ℕ) (hn : 2 ≤ n) :
    IsUnitBall (hybridV1 n) ∧ IsUnitBall (hybridV2 n) ∧ IsUnitBall (hybridV3 n) ∧
    radMaxThree (hybridV1 n) (hybridV2 n) (hybridV3 n) = (1 + Real.sqrt 2) / 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hinv : 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = Real.sqrt 2 := by
      field_simp [ne_of_gt hpos]
      linarith [hsq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold IsUnitBall
      rw [Fin.sum_univ_two]
      simp only [hybridV1, Fin.val_zero, Fin.val_one, ite_true, ite_false, one_ne_zero]
      rw [div_pow, one_pow, hsq]
      norm_num
    · unfold IsUnitBall
      rw [Fin.sum_univ_two]
      simp only [hybridV2, Fin.val_zero, Fin.val_one, ite_true, ite_false, one_ne_zero]
      rw [neg_sq, div_pow, one_pow, hsq]
      norm_num
    · unfold IsUnitBall
      rw [Fin.sum_univ_two]
      simp only [hybridV3, Fin.val_zero, Fin.val_one, ite_true, ite_false, one_ne_zero]
      norm_num
    · unfold radMaxThree
      simp only [sum_cube_succ, sum_fin_bool_zero, Fin.sum_univ_two,
        Fin.cons_zero, cons_one, sign_true, sign_false, hybridV1, hybridV2, hybridV3,
        Fin.val_zero, Fin.val_one, one_ne_zero, ite_true, ite_false, one_mul, neg_mul,
        neg_zero, add_zero, neg_neg]
      have hm1 : max (max (1 / Real.sqrt 2 + 1 / Real.sqrt 2) (1 / Real.sqrt 2 + -(1 / Real.sqrt 2))) (-1 : ℝ) = Real.sqrt 2 := by
        rw [hinv, add_neg_cancel, max_eq_left (a := Real.sqrt 2) (b := 0) (le_of_lt hpos),
            max_eq_left (by linarith)]
      have hm2 : max (max (1 / Real.sqrt 2 + -(1 / Real.sqrt 2)) (1 / Real.sqrt 2 + 1 / Real.sqrt 2)) (-1 : ℝ) = Real.sqrt 2 := by
        rw [add_neg_cancel, hinv, max_eq_right (a := 0) (b := Real.sqrt 2) (le_of_lt hpos),
            max_eq_left (by linarith)]
      have hm3 : max (max (-(1 / Real.sqrt 2) + 1 / Real.sqrt 2) (-(1 / Real.sqrt 2) + -(1 / Real.sqrt 2))) (1 : ℝ) = 1 := by
        rw [neg_add_cancel]
        have hneg : -(1 / Real.sqrt 2) + -(1 / Real.sqrt 2) ≤ 0 := by linarith [div_pos one_pos hpos]
        rw [max_eq_left (a := 0) hneg, max_eq_right (by norm_num)]
      have hm4 : max (max (-(1 / Real.sqrt 2) + -(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2) + 1 / Real.sqrt 2)) (1 : ℝ) = 1 := by
        rw [neg_add_cancel]
        have hneg : -(1 / Real.sqrt 2) + -(1 / Real.sqrt 2) ≤ 0 := by linarith [div_pos one_pos hpos]
        rw [max_eq_right (b := 0) hneg, max_eq_right (by norm_num)]
      rw [hm1, hm2, hm3, hm4]
      ring
  | succ m hm ih =>
    rcases ih with ⟨h1, h2, h3, heq⟩
    rw [hybridV1_snoc m hm, hybridV2_snoc m hm, hybridV3_snoc m hm]
    exact ⟨isUnitBall_snoc_zero h1, isUnitBall_snoc_zero h2, isUnitBall_snoc_zero h3,
      by rw [radMaxThree_append_zero, heq]⟩

/-- Universal exact attainment for all `n ≥ 2`: there exist three unit-ball vectors in `ℝⁿ`
achieving `radMaxThree v₁ v₂ v₃ = (1 + √2) / 2`. -/
theorem rademacher_max_three_sharp_all_n (n : ℕ) (hn : 2 ≤ n) :
    ∃ v₁ v₂ v₃ : Fin n → ℝ,
      IsUnitBall v₁ ∧ IsUnitBall v₂ ∧ IsUnitBall v₃ ∧
      radMaxThree v₁ v₂ v₃ = (1 + Real.sqrt 2) / 2 :=
  ⟨hybridV1 n, hybridV2 n, hybridV3 n, rademacher_max_three_sharp_hybrid n hn⟩

private lemma four_max3_pigeonhole (f : Fin 4 → Fin 3 → ℝ) (r : ℝ)
    (hsingle : ∀ s j, f s j ≤ r)
    (hpair : ∀ s t j, s ≠ t → f s j + f t j ≤ 2) :
    max (max (f 0 0) (f 0 1)) (f 0 2) +
    max (max (f 1 0) (f 1 1)) (f 1 2) +
    (max (max (f 2 0) (f 2 1)) (f 2 2) +
     max (max (f 3 0) (f 3 1)) (f 3 2)) ≤ 2 + 2 * r := by
  have hex : ∀ s : Fin 4, ∃ j : Fin 3, max (max (f s 0) (f s 1)) (f s 2) = f s j := by
    intro s
    rcases max_choice (max (f s 0) (f s 1)) (f s 2) with h | h
    · rcases max_choice (f s 0) (f s 1) with h' | h'
      · exact ⟨0, by rw [h, h']⟩
      · exact ⟨1, by rw [h, h']⟩
    · exact ⟨2, h⟩
  rcases hex 0 with ⟨j0, hj0⟩
  rcases hex 1 with ⟨j1, hj1⟩
  rcases hex 2 with ⟨j2, hj2⟩
  rcases hex 3 with ⟨j3, hj3⟩
  rw [hj0, hj1, hj2, hj3]
  have hpig : j0 = j1 ∨ j0 = j2 ∨ j0 = j3 ∨ j1 = j2 ∨ j1 = j3 ∨ j2 = j3 := by
    have := j0.isLt; have := j1.isLt; have := j2.isLt; have := j3.isLt
    omega
  rcases hpig with h | h | h | h | h | h
  · rw [h]; linarith [hpair 0 1 j1 (by decide), hsingle 2 j2, hsingle 3 j3]
  · rw [h]; linarith [hpair 0 2 j2 (by decide), hsingle 1 j1, hsingle 3 j3]
  · rw [h]; linarith [hpair 0 3 j3 (by decide), hsingle 1 j1, hsingle 2 j2]
  · rw [h]; linarith [hpair 1 2 j2 (by decide), hsingle 0 j0, hsingle 3 j3]
  · rw [h]; linarith [hpair 1 3 j3 (by decide), hsingle 0 j0, hsingle 2 j2]
  · rw [h]; linarith [hpair 2 3 j3 (by decide), hsingle 0 j0, hsingle 1 j1]

/-- Complete direct proof in dimension `n = 2` for all unit-ball triples. -/
theorem rademacher_max_three_n2_exact
    (v₁ v₂ v₃ : Fin 2 → ℝ)
    (h₁ : IsUnitBall v₁) (h₂ : IsUnitBall v₂) (h₃ : IsUnitBall v₃) :
    radMaxThree v₁ v₂ v₃ ≤ (1 + Real.sqrt 2) / 2 := by
  have hbound : ∀ v : Fin 2 → ℝ, IsUnitBall v →
      v 0 + v 1 ≤ Real.sqrt 2 ∧ v 0 + -v 1 ≤ Real.sqrt 2 ∧
      -v 0 + v 1 ≤ Real.sqrt 2 ∧ -v 0 + -v 1 ≤ Real.sqrt 2 ∧
      v 0 ≤ 1 ∧ -v 0 ≤ 1 ∧ v 1 ≤ 1 ∧ -v 1 ≤ 1 := by
    intro v hv
    unfold IsUnitBall at hv
    rw [Fin.sum_univ_two] at hv
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hadd : (v 0 + v 1) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
      have : (v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2 = 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
      linarith [sq_nonneg (v 0 - v 1), hv, hsq2]
    have hsub : (v 0 - v 1) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
      have : (v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2 = 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
      linarith [sq_nonneg (v 0 + v 1), hv, hsq2]
    have h1a : |v 0 + v 1| ≤ Real.sqrt 2 := by
      nlinarith [sq_abs (v 0 + v 1), abs_nonneg (v 0 + v 1), hadd, hpos2]
    have h1b : |v 0 - v 1| ≤ Real.sqrt 2 := by
      nlinarith [sq_abs (v 0 - v 1), abs_nonneg (v 0 - v 1), hsub, hpos2]
    have ha1 : (v 0) ^ 2 ≤ 1 := by linarith [sq_nonneg (v 1), hv]
    have hb1 : (v 1) ^ 2 ≤ 1 := by linarith [sq_nonneg (v 0), hv]
    refine ⟨(le_abs_self _).trans h1a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := le_abs_self (v 0 - v 1); linarith
    · have := neg_le_abs (v 0 - v 1); linarith
    · have := neg_le_abs (v 0 + v 1); linarith
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  have b1 := hbound v₁ h₁
  have b2 := hbound v₂ h₂
  have b3 := hbound v₃ h₃
  unfold radMaxThree
  simp only [sum_cube_succ, sum_fin_bool_zero, Fin.sum_univ_two,
    Fin.cons_zero, cons_one, sign_true, sign_false, one_mul, neg_mul]
  let f : Fin 4 → Fin 3 → ℝ := fun s j =>
    match s, j with
    | 0, 0 => v₁ 0 + v₁ 1
    | 0, 1 => v₂ 0 + v₂ 1
    | 0, 2 => v₃ 0 + v₃ 1
    | 1, 0 => v₁ 0 + -v₁ 1
    | 1, 1 => v₂ 0 + -v₂ 1
    | 1, 2 => v₃ 0 + -v₃ 1
    | 2, 0 => -v₁ 0 + v₁ 1
    | 2, 1 => -v₂ 0 + v₂ 1
    | 2, 2 => -v₃ 0 + v₃ 1
    | 3, 0 => -v₁ 0 + -v₁ 1
    | 3, 1 => -v₂ 0 + -v₂ 1
    | 3, 2 => -v₃ 0 + -v₃ 1
  have h4 := four_max3_pigeonhole f (Real.sqrt 2)
    (by
      intro s j
      fin_cases s <;> fin_cases j <;> simp [f] <;>
        linarith [b1.1, b1.2.1, b1.2.2.1, b1.2.2.2.1,
                  b2.1, b2.2.1, b2.2.2.1, b2.2.2.2.1,
                  b3.1, b3.2.1, b3.2.2.1, b3.2.2.2.1])
    (by
      intro s t j hne
      fin_cases s <;> fin_cases t <;> fin_cases j <;>
        first | exact absurd rfl hne |
          (simp [f]; linarith [b1.2.2.2.2.1, b1.2.2.2.2.2.1, b1.2.2.2.2.2.2.1, b1.2.2.2.2.2.2.2,
                               b2.2.2.2.2.1, b2.2.2.2.2.2.1, b2.2.2.2.2.2.2.1, b2.2.2.2.2.2.2.2,
                               b3.2.2.2.2.1, b3.2.2.2.2.2.1, b3.2.2.2.2.2.2.1, b3.2.2.2.2.2.2.2]))
  simp only [f] at h4
  linarith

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
  let v₁ : Fin n → ℝ := fun i => if i.val = 0 then R else 0
  let v₂ : Fin n → ℝ := fun i => if i.val = 0 then -R else 0
  let v₃ : Fin n → ℝ := fun _ => 0
  refine ⟨v₁, v₂, v₃, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [v₁]
    · intro b _ hb; have hbv : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [v₁, hbv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [v₂]
    · intro b _ hb; have hbv : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [v₂, hbv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [v₃]
  · have hR0 : 0 ≤ R := by linarith [Real.sqrt_nonneg 2]
    unfold radMaxThree
    have hterm : ∀ ε : Fin n → Bool,
        max (max (∑ i : Fin n, sign (ε i) * v₁ i) (∑ i : Fin n, sign (ε i) * v₂ i))
            (∑ i : Fin n, sign (ε i) * v₃ i) = R := by
      intro ε
      have h1 : (∑ i : Fin n, sign (ε i) * v₁ i) = sign (ε ⟨0, hn⟩) * R := by
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp [v₁]
        · intro b _ hb; have hbv : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [v₁, hbv]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (∑ i : Fin n, sign (ε i) * v₂ i) = -(sign (ε ⟨0, hn⟩) * R) := by
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp [v₂]
        · intro b _ hb; have hbv : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [v₂, hbv]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h3 : (∑ i : Fin n, sign (ε i) * v₃ i) = 0 := by simp [v₃]
      rw [h1, h2, h3]
      cases ε ⟨0, hn⟩
      · simp only [sign_false, neg_mul, one_mul, neg_neg]
        rw [max_eq_right (a := -R) (b := R) (by linarith), max_eq_left hR0]
      · simp only [sign_true, one_mul]
        rw [max_eq_left (a := R) (b := -R) (by linarith), max_eq_left hR0]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
    rw [hcast]
    have heq : (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * R) = R := by field_simp [hpow]
    rw [heq]
    exact hR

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
  let s : ℝ := Real.sqrt (3 / 2)
  let Z : Fin 6 → Fin 3 → ℝ := fun ω j =>
    match ω, j with
    | 0, 0 => s   | 0, 1 => -s  | 0, 2 => 0
    | 1, 0 => -s  | 1, 1 => s   | 1, 2 => 0
    | 2, 0 => 0   | 2, 1 => s   | 2, 2 => -s
    | 3, 0 => 0   | 3, 1 => -s  | 3, 2 => s
    | 4, 0 => -s  | 4, 1 => 0   | 4, 2 => s
    | 5, 0 => s   | 5, 1 => 0   | 5, 2 => -s
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  refine ⟨Z, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [Z, Fin.sum_univ_six]
  · intro j
    fin_cases j <;> simp [Z, Fin.sum_univ_six, hsq] <;> norm_num
  · have hm1 : max (max s (-s)) 0 = s := by
      rw [max_eq_left (a := s) (b := -s) (by linarith), max_eq_left hs0]
    have hm2 : max (max (-s) s) 0 = s := by
      rw [max_eq_right (a := -s) (b := s) (by linarith), max_eq_left hs0]
    have hm3 : max (max 0 s) (-s) = s := by
      rw [max_eq_right (a := 0) (b := s) hs0, max_eq_left (by linarith)]
    have hm4 : max (max 0 (-s)) s = s := by
      rw [max_eq_left (a := 0) (b := -s) (by linarith), max_eq_right hs0]
    have hm5 : max (max (-s) 0) s = s := by
      rw [max_eq_right (a := -s) (b := 0) (by linarith), max_eq_right hs0]
    have hm6 : max (max s 0) (-s) = s := by
      rw [max_eq_left (a := s) (b := 0) hs0, max_eq_left (by linarith)]
    simp only [Z, Fin.sum_univ_six]
    rw [hm1, hm2, hm3, hm4, hm5, hm6]
    ring
  · have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have h2lt3 : 2 * Real.sqrt 2 < 3 := by nlinarith [h2, h2pos]
    have hsq_lt : ((1 + Real.sqrt 2) / 2) ^ 2 < s ^ 2 := by
      rw [hsq]
      nlinarith [h2, h2lt3]
    nlinarith [h2pos, hs0, hsq_lt]

end ThreeVectorRademacher
