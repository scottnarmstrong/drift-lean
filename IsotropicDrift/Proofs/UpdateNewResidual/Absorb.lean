/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Scales.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Absorbing `(1+n)² C_d^{n+2}` into a power of `r_n` (Section 11)

`m_{n+1} ≥ (1 + τ/2) m_n` gives `m_n ≥ m₋₂ (1 + n τ / 2)`, so at a large base scale
`A (1+n)² c^{n+2} ≤ r_n^{δ}` for every `n`, for any constants `A`, `c ≥ 1`, `δ > 0`.
-/

public section

open Real

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `m₋₂ + n ≤ m_n`. -/
theorem newres_m_ge_base {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α)
    (S : ScaleParameters K α) (n : ℕ) : S.mBase + n ≤ S.m n := by
  have hτ : 0 < K.tau α := hierarchy_tau_pos hα
  unfold ScaleParameters.m
  rw [mShifted_eq_exponent]
  exact (Scales.base_add_le_exponent hτ S.one_le_mBase (n + 2)).trans' (by omega)

/-- `m_n ≥ m₋₂ (1 + n τ/2)`. -/
theorem newres_m_growth {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α) (S : ScaleParameters K α)
    (n : ℕ) : (S.mBase : ℝ) * (1 + n * (K.tau α / 2)) ≤ S.m n := by
  have hτ : 0 < K.tau α := hierarchy_tau_pos hα
  induction n with
  | zero =>
    have : S.mBase ≤ S.m 0 := by
      have h := newres_m_ge_base hα S 0
      omega
    simpa using (by exact_mod_cast this : (S.mBase : ℝ) ≤ S.m 0)
  | succ k ih =>
    have hstep : (1 + K.tau α / 2) * (S.m k : ℝ) ≤ S.m (k + 1) := by
      have h := (Scales.exponent_step_bounds (m₀ := S.mBase) hτ.le (k + 2)).1
      simpa only [ScaleParameters.m, mShifted_eq_exponent, Nat.add_assoc] using h
    have hb : (S.mBase : ℝ) ≤ S.m k := by
      have h := newres_m_ge_base hα S k
      have : S.mBase ≤ S.m k := by omega
      exact_mod_cast this
    push_cast
    nlinarith only [hstep, ih, hb, hτ]

/-- **Exponential absorption** at a large base scale. -/
theorem newres_exp_absorb (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) (A c δ : ℝ)
    (hA : 0 ≤ A) (hc : 1 ≤ c) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      A * ((1 + (n : ℝ)) ^ 2 * c ^ (n + 2)) ≤ S.r n ^ δ := by
  have hτ : 0 < K.tau α := hierarchy_tau_pos hα
  have h3 : (1 : ℝ) < 3 := by norm_num
  set X : ℝ := A * c ^ 2 + 1 with hX
  set b : ℝ := 4 * c with hb
  have hX1 : 1 ≤ X := by
    have : 0 ≤ A * c ^ 2 := by positivity
    linarith only [this]
  have hb1 : 1 ≤ b := by linarith only [hc]
  refine ⟨⌈max (Real.logb 3 X / δ) (Real.logb 3 b / (δ * (K.tau α / 2)))⌉₊, fun S hS n => ?_⟩
  have hM : max (Real.logb 3 X / δ) (Real.logb 3 b / (δ * (K.tau α / 2))) ≤ S.mBase :=
    (Nat.le_ceil _).trans (by exact_mod_cast hS)
  have hX3 : X ≤ (3 : ℝ) ^ (δ * S.mBase) := by
    have : Real.logb 3 X ≤ δ * S.mBase := by
      have := (le_max_left _ _).trans hM
      rw [div_le_iff₀ hδ] at this
      linarith only [this]
    calc X = (3 : ℝ) ^ (Real.logb 3 X) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith only [hX1])).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h3.le this
  have hb3 : b ≤ (3 : ℝ) ^ (δ * (K.tau α / 2) * S.mBase) := by
    have : Real.logb 3 b ≤ δ * (K.tau α / 2) * S.mBase := by
      have := (le_max_right _ _).trans hM
      rw [div_le_iff₀ (by positivity)] at this
      linarith only [this]
    calc b = (3 : ℝ) ^ (Real.logb 3 b) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith only [hb1])).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h3.le this
  -- the polynomial factor
  have hpoly : (1 + (n : ℝ)) ^ 2 ≤ 4 ^ n := by
    have h1 : (1 + (n : ℝ)) ≤ 2 ^ n := by
      have := Nat.lt_two_pow_self (n := n)
      exact_mod_cast (by omega : 1 + n ≤ 2 ^ n)
    calc (1 + (n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by gcongr
      _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hlhs : A * ((1 + (n : ℝ)) ^ 2 * c ^ (n + 2)) ≤ X * b ^ n := by
    have e1 : A * ((1 + (n : ℝ)) ^ 2 * c ^ (n + 2)) = (A * c ^ 2) * ((1 + (n : ℝ)) ^ 2 * c ^ n) := by
      ring
    rw [e1]
    have e2 : b ^ n = 4 ^ n * c ^ n := by rw [hb, mul_pow]
    rw [e2]
    have h4 : (1 + (n : ℝ)) ^ 2 * c ^ n ≤ 4 ^ n * c ^ n := by gcongr
    have h5 : 0 ≤ A * c ^ 2 := by positivity
    nlinarith only [h4, h5, hX, mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n) (pow_nonneg (by linarith only [hc] : (0:ℝ) ≤ c) n)]
  have hmn := newres_m_growth hα S n
  have hr : S.r n = (3 : ℝ) ^ (S.m n : ℝ) := by
    unfold ScaleParameters.r
    rw [Real.rpow_natCast]
  have hrp : S.r n ^ δ = (3 : ℝ) ^ ((S.m n : ℝ) * δ) := by
    rw [hr, ← Real.rpow_mul (by norm_num)]
  have hbn : b ^ n ≤ ((3 : ℝ) ^ (δ * (K.tau α / 2) * S.mBase)) ^ n :=
    pow_le_pow_left₀ (by linarith only [hb1]) hb3 n
  have hbn' : ((3 : ℝ) ^ (δ * (K.tau α / 2) * S.mBase)) ^ n =
      (3 : ℝ) ^ (δ * (K.tau α / 2) * S.mBase * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc A * ((1 + (n : ℝ)) ^ 2 * c ^ (n + 2)) ≤ X * b ^ n := hlhs
    _ ≤ (3 : ℝ) ^ (δ * S.mBase) * (3 : ℝ) ^ (δ * (K.tau α / 2) * S.mBase * n) := by
        rw [← hbn']
        exact mul_le_mul hX3 hbn (by positivity) (by positivity)
    _ = (3 : ℝ) ^ (δ * S.mBase + δ * (K.tau α / 2) * S.mBase * n) := by
        rw [← Real.rpow_add (by norm_num)]
    _ ≤ (3 : ℝ) ^ ((S.m n : ℝ) * δ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have := mul_le_mul_of_nonneg_right hmn hδ.le
        nlinarith only [this]
    _ = S.r n ^ δ := hrp.symm

end IsotropicDrift.Construction

end
