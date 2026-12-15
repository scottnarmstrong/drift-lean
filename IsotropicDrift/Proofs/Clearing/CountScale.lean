/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.Clearing.Standing
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Window
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Scales.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Generation counts under the dimensional radius-ratio bound -/

public section

open Filter

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem mShifted_succ_le_twice (S : ScaleParameters K α) (i : ℕ) :
    S.mShifted (i + 1) ≤ 2 * S.mShifted i := by
  rw [ScaleParameters.mShifted, Nat.ceil_le]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [hierarchy_tau_le (K := K) (α := α)]

private theorem mShifted_add_le (S : ScaleParameters K α) (i j : ℕ) :
    S.mShifted (i + j) ≤ 2 ^ j * S.mShifted i := by
  induction j with
  | zero => simp only [Nat.add_zero, pow_zero, one_mul, le_refl]
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    exact (mShifted_succ_le_twice S (i + j)).trans (Nat.mul_le_mul_left 2 ih)

private theorem cSharp_le_tau (hSep : 0 ≤ K.rSep) (hα : 1 < α) : K.cSharp α ≤ K.tau α := by
  have hx : 3 ≤ 30 * (2 * K.cShell + 4 * K.rSep + 4) := by
    linarith only [hSep, K.two_le_cShell]
  have hlog : 1 ≤ Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [hx])).2 (by rwa [Real.rpow_one])
  have hden := mul_le_mul (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 3 ^ d) hlog
    zero_le_one (by positivity : (0 : ℝ) ≤ 3 ^ d)
  have hτ := (hierarchy_tau_pos (K := K) hα).le
  unfold DimensionalConstants.cSharp
  exact (div_le_self (div_nonneg hτ (by positivity)) (by rwa [one_mul] at hden)).trans
    (div_le_self hτ (by norm_num))

private theorem count_le_base_power (S : ScaleParameters K α) (hSep : 0 ≤ K.rSep)
    (k : ℕ) (hk : 9 ≤ k) :
    20 + (S.capN (k + 3) : ℝ) ≤ 21 + 8192 * (K.tau α * (S.m (k - 9) : ℝ)) := by
  have hτ := hierarchy_tau_pos (K := K) S.one_lt_alpha
  have harg : 3 ≤ 30 * (2 * K.cShell + 4 * K.rSep + 4) := by
    linarith only [hSep, K.two_le_cShell]
  have hsharp : 0 ≤ K.cSharp α := by
    unfold DimensionalConstants.cSharp
    have hlog : 0 ≤ Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
      Real.logb_nonneg (by norm_num) (by linarith only [harg])
    positivity
  have h := Nat.ceil_lt_add_one (a := K.cSharp α * (S.m (k + 3 + 1) : ℝ))
    (mul_nonneg hsharp (Nat.cast_nonneg _))
  have hm : (S.m (k + 3 + 1) : ℝ) ≤ 8192 * (S.m (k - 9) : ℝ) := by
    have he : k - 9 + 2 + 13 = k + 3 + 1 + 2 := by omega
    have hb := mShifted_add_le S (k - 9 + 2) 13
    rw [he] at hb
    change S.m (k + 3 + 1) ≤ 2 ^ 13 * S.m (k - 9) at hb
    exact_mod_cast hb
  have hc := mul_le_mul_of_nonneg_right (cSharp_le_tau hSep S.one_lt_alpha)
    (Nat.cast_nonneg (S.m (k + 3 + 1)) : (0 : ℝ) ≤ _)
  have hm' := mul_le_mul_of_nonneg_left hm hτ.le
  change (S.capN (k + 3) : ℝ) < _ at h
  linarith only [h, hc, hm']

private theorem eventually_count_power (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, ∀ y : ℝ, B ≤ y → M * (21 + 8192 * y) ≤ (3 : ℝ) ^ (y / 100) := by
  let b := Real.log 3 / 100
  have hb : 0 < b := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ht := (Real.tendsto_exp_div_pow_atTop 1).comp
    (tendsto_id.const_mul_atTop hb : Tendsto (fun y : ℝ => b * y) atTop atTop)
  have hEv := ht.eventually_ge_atTop (8213 * M / b)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hEv
  refine ⟨max 1 B, fun y hy => ?_⟩
  have h₁ : 1 ≤ y := (le_max_left _ _).trans hy
  have h₂ := hB y ((le_max_right _ _).trans hy)
  change 8213 * M / b ≤ Real.exp (b * y) / (b * y) ^ 1 at h₂
  rw [pow_one] at h₂
  have h₃ := (le_div_iff₀ (mul_pos hb (by linarith only [h₁]))).mp h₂
  have he : 8213 * M / b * (b * y) = M * (8213 * y) := by field_simp
  rw [he] at h₃
  have h₄ : 21 + 8192 * y ≤ 8213 * y := by linarith only [h₁]
  refine (mul_le_mul_of_nonneg_left h₄ hM).trans (h₃.trans_eq ?_)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  congr 1
  dsimp [b]
  ring

/-- The generation count is absorbed by the small scale power of Section 8
under a bound on `g` chosen before the hierarchy and the scale parameters. -/
theorem exists_clearing_count_power (d : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (K : DimensionalConstants d) (α : ℝ) (S : ScaleParameters K α),
      gHole S ≤ ε → ∀ k : ℕ, 9 ≤ k →
      M * (20 + (S.capN (k + 3) : ℝ)) ≤ S.r (k - 9) ^ (K.tau α / 100) := by
  obtain ⟨B, hB⟩ := eventually_count_power M hM
  let ε := 2 * cRad d * cAttach d * (3 : ℝ) ^ (-B)
  have hcR : 0 < cRad d := by unfold cRad; positivity
  have hcA : 0 < cAttach d := by unfold cAttach mAttach; positivity
  refine ⟨ε, mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro K α S hg k hk
  have hτ := hierarchy_tau_pos (K := K) S.one_lt_alpha
  have hbase := tau_mul_base_ge_of_gHole_le S B hg
  have hm : (S.mBase : ℝ) ≤ S.m (k - 9) := by
    rw [ScaleParameters.m, mShifted_eq_exponent]
    exact_mod_cast (Nat.le_add_right _ _).trans (Scales.base_add_le_exponent hτ S.one_le_mBase _)
  have hy := hbase.trans (mul_le_mul_of_nonneg_left hm hτ.le)
  have hSep : 0 ≤ K.rSep := (mul_nonneg (by norm_num) hcR.le).trans K.rSep_ge
  refine (mul_le_mul_of_nonneg_left (count_le_base_power S hSep k hk) hM).trans ((hB _ hy).trans_eq ?_)
  rw [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

end IsotropicDrift.Construction
