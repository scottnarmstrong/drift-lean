/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
import IsotropicDrift.Foundations.Params.Exponents
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Depth growth and power-law absorption

The paper, Section 15.
-/

public section

open Filter Set
open scoped Topology

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- The depth factor from Section 15 grows polynomially in the cube exponent.
The power is independent of the scale sequence. -/
theorem depth_pow_le_polynomial (hα : 1 < α) {CD : ℝ} (hCD : 1 ≤ CD) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (S : ScaleParameters K α) (N m : ℕ),
      S.m N ≤ m → CD ^ (N + 1) ≤ CD * (m : ℝ) ^ B := by
  let a := 1 + K.tau α / 2
  have ha : 1 < a := by dsimp only [a]; linarith only [K.tau_pos hα]
  let B := Real.logb a CD
  have hB : 0 ≤ B := Real.logb_nonneg ha hCD
  refine ⟨B, hB, fun S N m hm => ?_⟩
  have hshift (n : ℕ) : (S.mShifted n : ℝ) ≥ a ^ n * S.mBase := by
    induction n with
    | zero => simp [ScaleParameters.mShifted]
    | succ n ih =>
      rw [ScaleParameters.mShifted, pow_succ, mul_right_comm, mul_comm _ a]
      exact (mul_le_mul_of_nonneg_left ih (zero_lt_one.trans ha).le).trans (Nat.le_ceil _)
  have hbase : (1 : ℝ) ≤ S.mBase := by exact_mod_cast S.one_le_mBase
  have hN : a ^ N ≤ a ^ (N + 2) := pow_le_pow_right₀ ha.le (Nat.le_add_right _ _)
  have hpow : a ^ N ≤ (m : ℝ) :=
    hN.trans ((le_mul_of_one_le_right (by positivity) hbase).trans
      ((hshift (N + 2)).trans (by exact_mod_cast hm)))
  have he : a ^ B = CD := Real.rpow_logb (zero_lt_one.trans ha) ha.ne'
    (zero_lt_one.trans_le hCD)
  rw [pow_succ, mul_comm, ← he, ← Real.rpow_natCast (a ^ B), ← Real.rpow_mul
    (zero_lt_one.trans ha).le, mul_comm B, Real.rpow_mul (zero_lt_one.trans ha).le, Real.rpow_natCast]
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hpow hB) (zero_lt_one.trans_le hCD).le

/-- A strict gain in the exponent absorbs any polynomial loss for all cube
exponents at least one, as in Section 15. The multiplier can depend on the gain. -/
theorem exists_mul_triadic_rpow_bound (B : ℝ) {a γ : ℝ} (hγ : γ < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ B * (3 : ℝ) ^ (-a * m) ≤ C * (3 : ℝ) ^ (-γ * m) := by
  let b := (a - γ) * Real.log (3 : ℝ)
  have hb : 0 < b := mul_pos (sub_pos.mpr hγ) (Real.log_pos (by norm_num))
  let F : ℝ → ℝ := fun x => x ^ B * Real.exp (-b * x)
  have hF : Tendsto F atTop (𝓝 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero B b hb
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hF.eventually (gt_mem_nhds zero_lt_one))
  have hcont : ContinuousOn F (Icc 1 (max 1 T)) := by
    apply ContinuousOn.mul _ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact continuousOn_id.rpow_const (fun x hx => Or.inl (zero_lt_one.trans_le hx.1).ne')
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_max_left 1 T)) hcont
  refine ⟨max 1 (F x), zero_le_one.trans (le_max_left _ _), fun m hm => ?_⟩
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmF : F m ≤ max 1 (F x) := by
    by_cases h : T ≤ (m : ℝ)
    · exact (hT _ h).le.trans (le_max_left _ _)
    · exact (hx ⟨hm₁, (le_of_not_ge h).trans (le_max_right _ _)⟩).trans (le_max_right _ _)
  have hid : (3 : ℝ) ^ (-(a - γ) * (m : ℝ)) = Real.exp (-b * m) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    dsimp only [b]
    ring
  calc
    _ = F m * (3 : ℝ) ^ (-γ * (m : ℝ)) := by
      dsimp only [F]
      rw [← hid, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmF (Real.rpow_nonneg (by norm_num) _)

end IsotropicDrift.Foundations.DirichletCore
