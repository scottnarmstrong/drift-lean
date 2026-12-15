/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Scales.Basic

/-!
# The scale margin of the weights (Section 11)

At large base scale, `H = r_{n-1}` and `S = s_{ν+1} ≥ r_n` satisfy `10 d H ≤ S`: the hierarchy
exponents grow by the factor `1 + τ/2`, so `r_n / r_{n-1} ≥ 3^{τ m_{n-1}/2}` exceeds any
constant depending on `d`.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem substepScale_ge_r (p : ConstructionParams d) (n ν : ℕ) : p.S.r n ≤ substepScale p n ν := by
  unfold substepScale
  exact le_mul_of_one_le_right (by unfold ScaleParameters.r; positivity)
    (one_le_pow₀ (by norm_num))

/-- **The scale margin** `10 d r_{n-1} ≤ s_{ν+1}` at large base scale. -/
theorem weights_scale_margin :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
      10 * (d : ℝ) * (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d).rShifted (n + 1) ≤
        substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1) := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  have ht := hierarchy_tau_pos (K := K) hα
  refine ⟨⌈(20 * (d : ℝ)) / K.tau α⌉₊, fun T hT E η Λ n ν => ?_⟩
  set p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩ with hp
  have hm : T.mBase ≤ T.mShifted (n + 1) := by
    rw [mShifted_eq_exponent]
    exact (Scales.base_add_le_exponent ht T.one_le_mBase (n + 1)).trans' (Nat.le_add_right _ _)
  have hstep : (1 + K.tau α / 2) * (T.mShifted (n + 1) : ℝ) ≤ T.mShifted (n + 2) := by
    have := (Scales.exponent_step_bounds (m₀ := T.mBase) ht.le (n + 1)).1
    simpa only [mShifted_eq_exponent] using this
  have hbase : 20 * (d : ℝ) ≤ K.tau α * T.mBase := by
    have h1 : 20 * (d : ℝ) / K.tau α ≤ T.mBase :=
      (Nat.le_ceil _).trans (by exact_mod_cast hT)
    rw [div_le_iff₀ ht] at h1
    linarith
  have hgap : 10 * (d : ℝ) ≤ (T.mShifted (n + 2) : ℝ) - T.mShifted (n + 1) := by
    have : K.tau α * T.mBase ≤ K.tau α * T.mShifted (n + 1) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hm) ht.le
    linarith
  have hgapN : 10 * d + T.mShifted (n + 1) ≤ T.mShifted (n + 2) := by
    have : (10 * d + T.mShifted (n + 1) : ℝ) ≤ T.mShifted (n + 2) := by linarith
    exact_mod_cast this
  have hr : (p.rShifted (n + 1)) * (3 : ℝ) ^ (10 * d) ≤ T.r n := by
    unfold ConstructionParams.rShifted ScaleParameters.r ScaleParameters.m
    rw [← pow_add, add_comm]
    exact pow_le_pow_right₀ (by norm_num) hgapN
  have hd3 : (10 * d : ℝ) ≤ (3 : ℝ) ^ (10 * d) := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  have hH : 0 ≤ p.rShifted (n + 1) := by unfold ConstructionParams.rShifted; positivity
  calc 10 * (d : ℝ) * p.rShifted (n + 1) = (10 * d : ℝ) * p.rShifted (n + 1) := by ring
    _ ≤ (3 : ℝ) ^ (10 * d) * p.rShifted (n + 1) := mul_le_mul_of_nonneg_right hd3 hH
    _ ≤ T.r n := by rw [mul_comm]; exact hr
    _ ≤ _ := substepScale_ge_r p n (ν + 1)

end IsotropicDrift.Construction

end
