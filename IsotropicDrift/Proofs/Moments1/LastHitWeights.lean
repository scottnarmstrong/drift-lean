/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The Hölder weights `w_j` of the last-hit argument (Section 14) -/

public section

open Finset

namespace IsotropicDrift.Moments1

/-- `w_j = (100 (j+1)²)⁻¹` (Section 14). -/
@[expose] noncomputable def lastHitWeight (j : ℕ) : ℝ := (100 * ((j : ℝ) + 1) ^ 2)⁻¹

theorem lastHitWeight_eq (j : ℕ) : lastHitWeight j = (100 * ((j : ℝ) + 1) ^ 2)⁻¹ := rfl

theorem lastHitWeight_pos (j : ℕ) : 0 < lastHitWeight j := by
  unfold lastHitWeight
  positivity

theorem lastHitWeight_le_one (j : ℕ) : lastHitWeight j ≤ 1 := by
  unfold lastHitWeight
  have h : (1 : ℝ) ≤ 100 * ((j : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    linarith
  exact inv_le_one_of_one_le₀ h

private theorem telescoping_step {x : ℝ} (hx : 0 < x) :
    ((x + 1) ^ 2)⁻¹ ≤ 1 / x - 1 / (x + 1) := by
  have h : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
    field_simp
    ring
  rw [h, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hx])

private theorem tail_sum_le (N : ℕ) (hN : 8 ≤ N) :
    ∑ j ∈ Icc 9 N, (((j : ℝ) + 1) ^ 2)⁻¹ ≤ 1 / 9 - 1 / ((N : ℝ) + 1) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hx : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h := telescoping_step hx
    push_cast
    linarith only [ih, h]

/-- The weights of the dates `9, …, t` sum to less than `1/100 · 1/9`. -/
theorem sum_lastHitWeight_le (t : ℕ) : ∑ j ∈ Icc 9 t, lastHitWeight j ≤ 1 / 900 := by
  have h : ∀ j, lastHitWeight j = (1 / 100) * (((j : ℝ) + 1) ^ 2)⁻¹ := by
    intro j
    unfold lastHitWeight
    rw [mul_inv]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  rcases le_or_gt 8 t with ht | ht
  · have := tail_sum_le t ht
    have h1 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    linarith only [this, h1]
  · have : Icc 9 t = ∅ := Icc_eq_empty (by omega)
    rw [this]
    norm_num

end IsotropicDrift.Moments1

end
