/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents

/-!
# `p.update`, Step 8: the combination of the tail bounds (Section 11)

`exp(-r^{2δ₁}/2) + N exp(-c₁ r^{1.9δ₁}) ≤ exp(-r^{1.8δ₁})` at a large base scale, for every fixed
`c₁ > 0` and every number `N` of substep tests.
-/

public section

namespace IsotropicDrift.UpdateD

open IsotropicDrift

variable {d : ℕ}

private theorem delta1_pos' (K : DimensionalConstants d) {α : ℝ} (hd : 3 ≤ d) (hα : 1 < α) :
    0 < K.delta1 α := by
  have hτ := K.tau_pos hα
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [K.delta1_eq]
  positivity

/-- Real arithmetic behind `stage_tail_arith`, with `u = r^{1.8 δ₁}` and `w = r^{0.1 δ₁}`. -/
private theorem tail_arith_core {u w c₁ : ℝ} {N : ℕ} (hu : 1 ≤ u) (hc₁ : 0 < c₁)
    (hw : max 2 ((2 + Real.log (2 * (N + 1))) / c₁) ≤ w) :
    Real.exp (-(u * w ^ 2 / 2)) + N * Real.exp (-(c₁ * (u * w))) ≤ Real.exp (-u) := by
  have hw2 : 2 ≤ w := (le_max_left _ _).trans hw
  have hw3 : (2 + Real.log (2 * (N + 1))) / c₁ ≤ w := (le_max_right _ _).trans hw
  have hN : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
  have hlogN : 0 ≤ Real.log (2 * ((N : ℝ) + 1)) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h1 : Real.exp (-(u * w ^ 2 / 2)) ≤ 1 / 2 * Real.exp (-u) := by
    have h : -(u * w ^ 2 / 2) ≤ -u - Real.log 2 := by
      have h4 : 4 ≤ w ^ 2 := by nlinarith
      have : u * 4 ≤ u * w ^ 2 := mul_le_mul_of_nonneg_left h4 (by linarith)
      linarith
    calc Real.exp (-(u * w ^ 2 / 2)) ≤ Real.exp (-u - Real.log 2) := Real.exp_le_exp.mpr h
      _ = 1 / 2 * Real.exp (-u) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos]
        ring
  have h2 : N * Real.exp (-(c₁ * (u * w))) ≤ 1 / 2 * Real.exp (-u) := by
    have hcw : 2 + Real.log (2 * ((N : ℝ) + 1)) ≤ c₁ * w := by
      rw [div_le_iff₀ hc₁] at hw3
      linarith
    have h : -(c₁ * (u * w)) ≤ -u - Real.log (2 * ((N : ℝ) + 1)) := by
      have h5 : u * (2 + Real.log (2 * ((N : ℝ) + 1))) ≤ u * (c₁ * w) :=
        mul_le_mul_of_nonneg_left hcw (by linarith)
      have h6 : Real.log (2 * ((N : ℝ) + 1)) ≤ u * Real.log (2 * ((N : ℝ) + 1)) :=
        le_mul_of_one_le_left hlogN hu
      nlinarith
    have h' : Real.exp (-(c₁ * (u * w))) ≤ Real.exp (-u) / (2 * ((N : ℝ) + 1)) := by
      calc Real.exp (-(c₁ * (u * w))) ≤ Real.exp (-u - Real.log (2 * ((N : ℝ) + 1))) :=
            Real.exp_le_exp.mpr h
        _ = Real.exp (-u) / (2 * ((N : ℝ) + 1)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log _),
            Real.exp_log hN]
          ring
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    calc (N : ℝ) * Real.exp (-(c₁ * (u * w))) ≤ N * (Real.exp (-u) / (2 * ((N : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h' hN0
      _ = (N / (N + 1)) * (1 / 2 * Real.exp (-u)) := by field_simp
      _ ≤ 1 * (1 / 2 * Real.exp (-u)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by positivity)]
          linarith
      _ = _ := one_mul _
  linarith

/-- **Step 8 arithmetic** (Section 11): for every `c₁ > 0` and every `N`, at a large base scale,
`exp(-r^{2δ₁}/2) + N exp(-c₁ r^{1.9δ₁}) ≤ exp(-r^{1.8δ₁})`. -/
theorem stage_tail_arith (K : DimensionalConstants d) {α : ℝ} (hd : 3 ≤ d) (hα : 1 < α)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (N : ℕ) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      Real.exp (-(S.r n ^ (2 * K.delta1 α) / 2)) +
          N * Real.exp (-(c₁ * S.r n ^ (1.9 * K.delta1 α))) ≤
        Real.exp (-(S.r n ^ (1.8 * K.delta1 α))) := by
  have hδ := delta1_pos' K hd hα
  have hs : 0 < 0.1 * K.delta1 α := mul_pos (by norm_num) hδ
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_const_le_r_rpow K hα
    (max 2 ((2 + Real.log (2 * ((N : ℝ) + 1))) / c₁)) hs
  refine ⟨M, fun S hS n => ?_⟩
  have hw := hM S hS n
  have hr : 1 ≤ S.r n := by
    unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  have hu : 1 ≤ S.r n ^ (1.8 * K.delta1 α) := Real.one_le_rpow hr (by positivity)
  have hr0 : 0 < S.r n := zero_lt_one.trans_le hr
  have e1 : S.r n ^ (2 * K.delta1 α) =
      S.r n ^ (1.8 * K.delta1 α) * (S.r n ^ (0.1 * K.delta1 α)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
    congr 1
    push_cast
    ring
  have e2 : S.r n ^ (1.9 * K.delta1 α) =
      S.r n ^ (1.8 * K.delta1 α) * S.r n ^ (0.1 * K.delta1 α) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  rw [e1, e2]
  exact tail_arith_core hu hc₁ hw

end IsotropicDrift.UpdateD

end
