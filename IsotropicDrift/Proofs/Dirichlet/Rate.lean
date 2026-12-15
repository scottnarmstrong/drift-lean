/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
import IsotropicDrift.Foundations.DirichletCore.DepthRate
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The rate exponent of `t.dirichlet`

The paper, Section 15: every power of `R = 3^m` in the
conclusion has an exponent strictly larger than `γ = mainRate d τ p s`, so that a constant
absorbs the polynomial factors in `m`.
-/

public section

open IsotropicDrift.Construction IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Proofs.Dirichlet

variable {d : ℕ}

/-- A power `R^{-a}` with `a > γ` absorbs a polynomial factor `m^B`. -/
theorem exists_poly_rpow_bound (B : ℝ) {a γ : ℝ} (hγ : γ < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ B * ((3 : ℝ) ^ m) ^ (-a) ≤ C * (3 : ℝ) ^ (-(γ * m)) := by
  obtain ⟨C, hC, h⟩ := exists_mul_triadic_rpow_bound B hγ
  refine ⟨C, hC, fun m hm => ?_⟩
  have h1 : ((3 : ℝ) ^ m) ^ (-a) = (3 : ℝ) ^ (-a * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  have h2 : (3 : ℝ) ^ (-(γ * m)) = (3 : ℝ) ^ (-γ * m) := by rw [neg_mul]
  rw [h1, h2]
  exact h m hm

section Exponents

variable {K : DimensionalConstants d} {α : ℝ}

private theorem tau_facts (hα : 1 < α) : 0 < K.tau α ∧ K.tau α ≤ 1 / 128 :=
  ⟨K.tau_pos hα, K.tau_bounds.1⟩

/-- `γ` is below `τ / 16`. -/
theorem mainRate_lt_tau_div_sixteen (hd : 3 ≤ d) (hα : 1 < α) {p s : ℝ} (hp : (d : ℝ) < p) :
    mainRate d (K.tau α) p s < K.tau α / 16 := by
  obtain ⟨ht, -⟩ := tau_facts (K := K) hα
  have hd0 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith only [hp, hd0]
  have hθ : 1 - (d : ℝ) / p < 1 := by
    have : 0 < (d : ℝ) / p := div_pos (by linarith only [hd0]) hp0
    linarith only [this]
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have : K.tau α * (1 - (d : ℝ) / p) < K.tau α := by nlinarith only [ht, hθ]
  nlinarith only [this, hd0, ht]

/-- `γ` is below `τ(1 - d/p)/4`. -/
theorem mainRate_lt_tau_theta (hd : 3 ≤ d) (hα : 1 < α) {p s : ℝ} (hp : (d : ℝ) < p) :
    mainRate d (K.tau α) p s < K.tau α * (1 - (d : ℝ) / p) / 4 := by
  obtain ⟨ht, -⟩ := tau_facts (K := K) hα
  have hd0 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith only [hp, hd0]
  have hθ : 0 < 1 - (d : ℝ) / p := by
    rw [sub_pos, div_lt_one hp0]; exact hp
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  have hx : 0 < K.tau α * (1 - (d : ℝ) / p) := mul_pos ht hθ
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [hx, hd0]

/-- `γ` is below `τ / 5`. -/
theorem mainRate_lt_tau_div_five (hd : 3 ≤ d) (hα : 1 < α) {p s : ℝ} (hp : (d : ℝ) < p) :
    mainRate d (K.tau α) p s < K.tau α / 5 :=
  (mainRate_lt_tau_div_sixteen hd hα hp).trans (by
    have := (tau_facts (K := K) hα).1
    linarith only [this])

/-- `γ` is below `s τ² / 4`. -/
theorem mainRate_lt_s_tau_sq {s : ℝ} (hα : 1 < α) {p : ℝ} (hs : 0 < s) :
    mainRate d (K.tau α) p s < s * K.tau α ^ 2 / 4 := by
  have ht := (tau_facts (K := K) hα).1
  refine lt_of_le_of_lt (min_le_left _ _) ?_
  have : 0 < s * K.tau α ^ 2 := by positivity
  linarith only [this]

/-- `γ` is below `τ²/4 - δ/2`. -/
theorem mainRate_lt_tau_sq_sub_delta (hd : 3 ≤ d) (hα : 1 < α) {p s : ℝ} (hs1 : s ≤ 1) :
    mainRate d (K.tau α) p s < K.tau α ^ 2 / 4 - K.delta α / 2 := by
  have ht := (tau_facts (K := K) hα).1
  have hd0 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine lt_of_le_of_lt (min_le_left _ _) ?_
  rw [K.delta_eq]
  have h1 : s * K.tau α ^ 2 / 8 ≤ K.tau α ^ 2 / 8 := by
    have : s * K.tau α ^ 2 ≤ K.tau α ^ 2 := by nlinarith only [hs1, sq_nonneg (K.tau α)]
    linarith only [this]
  have h2 : K.tau α ^ 2 / (32000 * d) ≤ K.tau α ^ 2 / 96000 := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    nlinarith only [hd0]
  have h3 : 0 < K.tau α ^ 2 := by positivity
  linarith only [h1, h2, h3]

end Exponents

end IsotropicDrift.Proofs.Dirichlet
