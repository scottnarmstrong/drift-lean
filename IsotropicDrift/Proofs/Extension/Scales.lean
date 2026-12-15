/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
import IsotropicDrift.Proofs.Hierarchy.Window
import IsotropicDrift.Proofs.FixedObstacle.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Dimensional thresholds from the scale ratio

The count coefficient is proportional to the scale exponent parameter.
This matters when deriving the small-volume estimates uniformly as that
parameter tends to zero.
-/

public section

open Filter Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem exponent_le_double (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted (j + 1) ≤ 2 * S.mShifted j := by
  rw [ScaleParameters.mShifted, Nat.ceil_le]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [hierarchy_tau_le (K := K) (α := α)]

private theorem exponent_iterate_le (S : ScaleParameters K α) (j i : ℕ) :
    S.mShifted (j + i) ≤ 2 ^ i * S.mShifted j := by
  induction i with
  | zero => simp only [Nat.add_zero, pow_zero, one_mul, le_refl]
  | succ i ih =>
    exact (exponent_le_double S (j + i)).trans <|
      (Nat.mul_le_mul_left 2 ih).trans_eq (by rw [pow_succ]; ring)

theorem tau_mul_base_ge_of_extension_ratio (S : ScaleParameters K α) {M : ℝ}
    (h : gHole S ≤ (2 * cRad d * cAttach d) * (3 : ℝ) ^ (-M)) :
    M ≤ K.tau α * (S.mBase : ℝ) := by
  have ha : 0 < 2 * cRad d * cAttach d :=
    mul_pos (mul_pos (by norm_num) (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
  have hg : gammaStar S ≤ (3 : ℝ) ^ (-M) := le_of_mul_le_mul_left h ha
  unfold gammaStar ScaleParameters.r at hg
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at hg
  have he := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mp hg
  have hm : (S.m 0 : ℝ) ≤ 4 * (S.mBase : ℝ) := by
    exact_mod_cast (show S.mShifted 2 ≤ 4 * S.mShifted 0 from exponent_iterate_le S 0 2)
  have ht := hierarchy_tau_pos (K := K) S.one_lt_alpha
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ K.tau α / 4 by positivity)
  linarith only [he, hm']

private theorem cSharp_le_tau (S : ScaleParameters K α) :
    0 ≤ K.cSharp α ∧ K.cSharp α ≤ K.tau α := by
  have hsep : 0 ≤ K.rSep := (mul_nonneg (by norm_num) (cRad_pos d).le).trans K.rSep_ge
  have hx : 3 ≤ 30 * (2 * K.cShell + 4 * K.rSep + 4) := by
    linarith only [hsep, K.two_le_cShell]
  have hlog : 1 ≤ Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [hx])).mpr
      (by rwa [Real.rpow_one])
  have hd := mul_le_mul (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 3 ^ d) hlog zero_le_one
    (by positivity : (0 : ℝ) ≤ 3 ^ d)
  rw [one_mul] at hd
  have ht := hierarchy_tau_pos (K := K) S.one_lt_alpha
  unfold DimensionalConstants.cSharp
  exact ⟨by positivity, (div_le_self (by positivity) hd).trans
    (div_le_self ht.le (by norm_num))⟩

private theorem generation_cap_le (S : ScaleParameters K α) {k : ℕ} (hk : 9 ≤ k) :
    (S.capN (k + 3) : ℝ) ≤ 8192 * (K.tau α * (S.m (k - 9) : ℝ)) + 1 := by
  obtain ⟨h0, h1⟩ := cSharp_le_tau S
  have hi : k + 3 + 1 + 2 = (k - 9 + 2) + 13 := by omega
  have hm : (S.m (k + 3 + 1) : ℝ) ≤ 8192 * (S.m (k - 9) : ℝ) := by
    exact_mod_cast (show S.mShifted (k + 3 + 1 + 2) ≤ 8192 * S.mShifted (k - 9 + 2) from
      hi ▸ exponent_iterate_le S (k - 9 + 2) 13)
  unfold ScaleParameters.capN
  refine (Nat.ceil_lt_add_one (mul_nonneg h0 (Nat.cast_nonneg _))).le.trans ?_
  have h := mul_le_mul h1 hm (Nat.cast_nonneg _) (hierarchy_tau_pos S.one_lt_alpha).le
  linarith only [h]

private theorem exists_linear_le_rpow_atTop (C : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℝ, 100 ≤ M ∧ ∀ x : ℝ, M ≤ x → C * (21 + 8192 * x) ≤ (3 : ℝ) ^ (x / 100) := by
  have hb : 0 < Real.log 3 / 100 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ht := tendsto_exp_mul_div_rpow_atTop 1 (Real.log 3 / 100) hb
  obtain ⟨M, hM⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (8213 * C))
  refine ⟨max 100 M, le_max_left _ _, fun x hx => ?_⟩
  have hMx := hM x ((le_max_right _ _).trans hx)
  have hx₀ : 0 < x := (by norm_num : (0 : ℝ) < 100).trans_le ((le_max_left _ _).trans hx)
  rw [Real.rpow_one] at hMx
  have he := (le_div_iff₀ hx₀).mp hMx
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [show Real.log 3 * (x / 100) = (Real.log 3 / 100) * x by ring]
  apply le_trans _ he
  have hsmall : 21 + 8192 * x ≤ 8213 * x := by
      linarith only [(le_max_left 100 M).trans hx]
  calc
    _ ≤ C * (8213 * x) := mul_le_mul_of_nonneg_left hsmall hC
    _ = 8213 * C * x := by ring

/-- Uniform power bounds sufficient for the covered-fraction computation.
All thresholds depend only on the two coefficients being absorbed. -/
theorem exists_uniform_extension_scale_bounds (C₀ C₁ : ℝ) (h₀ : 0 < C₀) (h₁ : 0 ≤ C₁) :
    ∃ M : ℝ, 100 ≤ M ∧ ∀ {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α),
      M ≤ K.tau α * (S.mBase : ℝ) → ∀ k : ℕ, 9 ≤ k →
      C₀ ≤ S.r (k - 9) ^ (0.35 * K.tau α) ∧
        C₁ * (20 + (S.capN (k + 3) : ℝ)) ≤ S.r (k - 9) ^ (K.tau α / 100) := by
  obtain ⟨M, hM, hpow⟩ := exists_linear_le_rpow_atTop C₁ h₁
  refine ⟨max M (Real.logb 3 C₀ / 0.35), hM.trans (le_max_left _ _), ?_⟩
  intro K α S hS k hk
  let x := K.tau α * (S.m (k - 9) : ℝ)
  have ht := hierarchy_tau_pos (K := K) S.one_lt_alpha
  have hm : (S.mBase : ℝ) ≤ S.m (k - 9) := by
    rw [ScaleParameters.m, mShifted_eq_exponent]
    exact_mod_cast (Nat.le_add_right _ _).trans
      (Scales.base_add_le_exponent ht S.one_le_mBase (k - 9 + 2))
  have hx : max M (Real.logb 3 C₀ / 0.35) ≤ x :=
    hS.trans (mul_le_mul_of_nonneg_left hm ht.le)
  have hg := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.35)).mp ((le_max_right _ _).trans hx)
  constructor
  · unfold ScaleParameters.r
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    apply (Real.logb_le_iff_le_rpow (by norm_num) h₀).mp
    convert hg using 1
    dsimp only [x]
    ring
  · have hc : 20 + (S.capN (k + 3) : ℝ) ≤ 21 + 8192 * x := by
      linarith only [generation_cap_le S hk]
    refine (mul_le_mul_of_nonneg_left hc h₁).trans ((hpow x ((le_max_left _ _).trans hx)).trans_eq ?_)
    unfold ScaleParameters.r
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    dsimp only [x]
    ring

end IsotropicDrift.Construction

end
