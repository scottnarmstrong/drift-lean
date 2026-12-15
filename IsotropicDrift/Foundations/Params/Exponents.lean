/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Appendix A exponent inequalities

These estimates use the `Frozen` dimensional constants and moment order.
-/

public section

namespace IsotropicDrift.DimensionalConstants

variable {d : ℕ} (K : DimensionalConstants d) {α : ℝ}

/-- Positivity of the exponent in Appendix A. -/
theorem tau_pos (hα : 1 < α) : 0 < K.tau α := by
  unfold tau
  exact lt_min (by norm_num) (lt_min (by linarith only [hα]) (by linarith [K.gammaA_pos]))

/-- The two bounds on the minimum used in Appendix A. -/
theorem tau_bounds : K.tau α ≤ 1 / 128 ∧ 16 * K.tau α ≤ α - 1 := by
  have hg : K.tau α ≤ K.gammaA / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have ha : K.tau α ≤ (α - 1) / 16 :=
    (min_le_right _ _).trans (min_le_left _ _)
  constructor <;> linarith only [hg, ha, K.gammaA_le]

/-- The formula in Appendix A. -/
theorem delta1_eq : K.delta1 α = K.tau α / (2000 * d) := by
  unfold delta1 nSub
  push_cast
  ring_nf

/-- The formula in Appendix A. -/
theorem delta_eq : K.delta α = K.tau α ^ 2 / (32000 * d) := by
  rw [delta, K.delta1_eq]
  ring

/-- The five upper bounds for the secondary exponent in Appendix A. -/
theorem delta_bounds (hd : 3 ≤ d) (hα : 1 < α) :
    K.delta α ≤ min ((α - 1) / 16) (min ((d : ℝ) * K.tau α / 64)
      (min (1 / 16) (min (1 / (4 * d)) (K.tau α * (α - 1) / 32)))) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith only [hd']
  have ht := K.tau_pos hα
  obtain ⟨htmax, hαt⟩ := K.tau_bounds (α := α)
  have ht1 : K.tau α ≤ 1 := by linarith only [htmax]
  have hsq : K.tau α ^ 2 ≤ K.tau α := by
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right ht1 ht.le
  have hden : (0 : ℝ) < 32000 * d := by positivity
  rw [K.delta_eq]
  refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
  · apply (div_le_iff₀ hden).mpr
    have hb := mul_le_mul_of_nonneg_right hαt (show (0 : ℝ) ≤ d by positivity)
    have hc := mul_le_mul_of_nonneg_left hd1 ht.le
    nlinarith only [hsq, hb, hc]
  · apply (div_le_iff₀ hden).mpr
    have hb := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ (d : ℝ) * K.tau α by positivity)
    have hc := mul_le_mul_of_nonneg_left hd1 ht.le
    nlinarith only [hsq, hb, hc]
  · apply (div_le_iff₀ hden).mpr
    linarith only [hsq, ht1, hd1]
  · apply (div_le_div_iff₀ hden (by positivity)).mpr
    have hb : K.tau α ^ 2 * (4 * d) ≤ 1 * (4 * d) :=
      mul_le_mul_of_nonneg_right (hsq.trans ht1) (by positivity)
    linarith only [hb, hd1]
  · apply (div_le_iff₀ hden).mpr
    have hb := mul_le_mul_of_nonneg_left hαt (show 0 ≤ (d : ℝ) * K.tau α by positivity)
    have hc := mul_le_mul_of_nonneg_left hd1 (sq_nonneg (K.tau α))
    nlinarith only [hb, hc, sq_nonneg (K.tau α)]

private theorem cSharp_pos (K : DimensionalConstants d) (hα : 1 < α) :
    0 < K.cSharp α := by
  have hr : 0 ≤ K.rSep := le_trans (by rw [cRad]; positivity) K.rSep_ge
  have hlog : 0 < Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
    Real.logb_pos (by norm_num) (by linarith only [K.two_le_cShell, hr])
  unfold cSharp
  exact div_pos (div_pos (K.tau_pos hα) (by norm_num)) (mul_pos (by positivity) hlog)

/-- The ceiling and product inequalities in Appendix A. -/
theorem upsilon_bounds (hd : 3 ≤ d) (hα : 1 < α) :
    let τ := K.tau α
    let δ₁ := K.delta1 α
    let δ := K.delta α
    let U := (K.upsilon α : ℝ)
    let q := (2 : ℝ) * (⌈48000 * (d : ℝ) / τ ^ 2⌉₊ : ℝ)
    U * δ₁ * K.cSharp α ≥ 10 ^ 5 * (65 : ℝ) ^ d ∧
    U * δ₁ ≥ U * δ ∧ U * δ ≥ 4 * 10 ^ 5 * d ∧
    q ≤ 10 ^ 5 * d * τ⁻¹ ^ 2 ∧
    U ≥ 4 * 10 ^ 5 * d * δ⁻¹ ∧
    4 * 10 ^ 5 * (d : ℝ) * δ⁻¹ ≥ 4 * 10 ^ 5 * d * τ⁻¹ ^ 2 ∧
    4 * 10 ^ 5 * (d : ℝ) * τ⁻¹ ^ 2 ≥ 4 * q ∧
    U * δ₁ = 16 * τ⁻¹ * (U * δ) ∧
    16 * τ⁻¹ * (U * δ) ≥ 6 * 10 ^ 6 * d * τ⁻¹ ∧
    6 * 10 ^ 6 * (d : ℝ) * τ⁻¹ ≥ 40 * q * τ := by
  dsimp only
  set τ := K.tau α
  set δ₁ := K.delta1 α
  set δ := K.delta α
  set U := (K.upsilon α : ℝ)
  set q := (2 : ℝ) * (⌈48000 * (d : ℝ) / τ ^ 2⌉₊ : ℝ)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 0 < τ := K.tau_pos hα
  have htmax : τ ≤ 1 / 128 := K.tau_bounds.1
  have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; rw [K.delta1_eq]; positivity
  have hδeq : δ = τ * δ₁ / 16 := rfl
  have hδ : 0 < δ := by rw [hδeq]; positivity
  have hcs := cSharp_pos K hα
  have hU₁ : 4 * 10 ^ 5 * (d : ℝ) / δ ≤ U :=
    (Nat.le_ceil _).trans (by
      exact Nat.cast_le.mpr (le_max_left _ _))
  have hU₂ : 10 ^ 5 * (65 : ℝ) ^ d / (δ₁ * K.cSharp α) ≤ U :=
    (Nat.le_ceil _).trans (by
      exact Nat.cast_le.mpr (le_max_right _ _))
  have hprod := (div_le_iff₀ hδ).mp hU₁
  have hδ₁δ : δ ≤ δ₁ := by
    rw [hδeq]
    have h := mul_le_mul_of_nonneg_right (show τ ≤ 16 by linarith only [htmax]) hδ₁.le
    linarith only [h]
  have hδsq : δ ≤ τ ^ 2 := by
    dsimp only [δ]; rw [K.delta_eq]
    exact div_le_self (sq_nonneg _) (by linarith only [hd'])
  have hinv : τ⁻¹ ^ 2 ≤ δ⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ hδ hδsq
  have hfactor : 1 ≤ (d : ℝ) * τ⁻¹ ^ 2 := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right (show τ ≤ 1 by linarith only [htmax]) ht.le
    rw [one_mul]
    nlinarith only [h, htmax, hd']
  have hq : q ≤ 10 ^ 5 * (d : ℝ) * τ⁻¹ ^ 2 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 48000 * (d : ℝ) / τ ^ 2 by positivity)
    rw [div_eq_mul_inv, ← inv_pow] at hc
    dsimp only [q]
    rw [show 48000 * (d : ℝ) / τ ^ 2 = 48000 * d * τ⁻¹ ^ 2 by
      rw [inv_pow, div_eq_mul_inv]]
    linarith only [hc, hfactor]
  refine ⟨?_, mul_le_mul_of_nonneg_left hδ₁δ (Nat.cast_nonneg _), hprod, hq,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using (div_le_iff₀ (mul_pos hδ₁ hcs)).mp hU₂
  · simpa only [div_eq_mul_inv] using hU₁
  · exact mul_le_mul_of_nonneg_left hinv (by positivity)
  · linarith only [hq]
  · rw [hδeq]
    field_simp
  · have h := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr ht.le)
    linarith only [h, show 0 ≤ (d : ℝ) * τ⁻¹ by positivity]
  · have h := mul_le_mul_of_nonneg_right hq ht.le
    have hi : τ⁻¹ ^ 2 * τ = τ⁻¹ := by field_simp
    have hh : 10 ^ 5 * (d : ℝ) * τ⁻¹ ^ 2 * τ = 10 ^ 5 * d * τ⁻¹ := by
      rw [mul_assoc (10 ^ 5 * (d : ℝ)), hi]
    rw [hh] at h
    linarith only [h, show 0 ≤ (d : ℝ) * τ⁻¹ by positivity]

end IsotropicDrift.DimensionalConstants

end
