/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Interpolation and Young's inequality of the supremum bound

Pure measure theory behind "(interpolation, Young)" in Section 11:
for `|f| ≤ a` a.e. and `q < 2`, `‖f‖_{L²} ≤ a^{1-q/2} ‖f‖_{L^q}^{q/2}` (for any measure, hence
for the volume-normalized norms), and
`c x^{1-θ} y^θ ≤ x/2 + c' y` with `c'` depending on `c, θ` only.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace IsotropicDrift.UpdateOverlap

/-- **Interpolation**: `‖f‖_{L²} ≤ a^{1-q/2} ‖f‖_{L^q}^{q/2}` if `‖f‖ ≤ a` a.e. and `0 < q < 2`. -/
theorem ovSup_eLpNorm_two_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) {a : ℝ≥0∞}
    (ha : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ a) :
    eLpNorm f 2 μ ≤ a ^ (1 - q / 2) * eLpNorm f (ENNReal.ofReal q) μ ^ (q / 2) := by
  have hq : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2 (by simp) hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq0.le]
  simp only [ENNReal.toReal_ofNat]
  set Q : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ q ∂μ with hQ
  have hpt : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤ a ^ (2 - q) * Q := by
    rw [hQ, ← lintegral_const_mul'' _ (hf.enorm.pow_const q)]
    refine lintegral_mono_ae ?_
    filter_upwards [ha] with x hx
    have hsplit : ‖f x‖ₑ ^ (2 : ℝ) = ‖f x‖ₑ ^ (2 - q) * ‖f x‖ₑ ^ q := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith only [hq2]) hq0.le]
      norm_num
    rw [hsplit]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow hx (by linarith only [hq2])) _
  have h1 : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ (a ^ (2 - q) * Q) ^ (1 / (2 : ℝ)) :=
    ENNReal.rpow_le_rpow hpt (by norm_num)
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 2
  · ring
  · field_simp

/-- Squares are monotone reflecting in `[0,∞]`. -/
theorem ovSup_le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at this

/-- Weighted Young inequality on the reals. -/
private theorem ovSup_young_real {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {c : ℝ} (hc : 0 ≤ c)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c * (x ^ (1 - θ) * y ^ θ) ≤
      x / 2 + θ * ((2 * (1 - θ)) ^ (1 - θ) * c) ^ (1 / θ) * y := by
  have h1θ : 0 < 1 - θ := by linarith only [hθ1]
  have hb : 0 < 2 * (1 - θ) := by positivity
  set m : ℝ := (2 * (1 - θ)) ^ (1 - θ) * c with hm
  have hm0 : 0 ≤ m := mul_nonneg (Real.rpow_nonneg hb.le _) hc
  set κ : ℝ := m ^ (1 / θ) with hκ
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg hm0 _
  have hκθ : κ ^ θ = m := by
    rw [hκ, ← Real.rpow_mul hm0, one_div, inv_mul_cancel₀ hθ0.ne', Real.rpow_one]
  have hamgm := Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le
    (show 0 ≤ x / (2 * (1 - θ)) by positivity) (show 0 ≤ κ * y by positivity) (by ring)
  rw [Real.div_rpow hx hb.le, Real.mul_rpow hκ0 hy, hκθ] at hamgm
  have hp : 0 < (2 * (1 - θ)) ^ (1 - θ) := Real.rpow_pos_of_pos hb _
  have e1 : x ^ (1 - θ) / (2 * (1 - θ)) ^ (1 - θ) * (m * y ^ θ) = c * (x ^ (1 - θ) * y ^ θ) := by
    rw [hm]
    field_simp
  have e2 : (1 - θ) * (x / (2 * (1 - θ))) + θ * (κ * y) = x / 2 + θ * κ * y := by
    field_simp
  rw [e1, e2] at hamgm
  exact hamgm

/-- **Young's inequality in `[0,∞]`**: for `0 < θ < 1` and `c ≥ 0` there is `c' > 0`
(depending on `c, θ` only) with `c A^{1-θ} B^θ ≤ A/2 + c' B`. -/
theorem ovSup_young {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (c : ℝ) (hc : 0 ≤ c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ A B : ℝ≥0∞,
      ENNReal.ofReal c * (A ^ (1 - θ) * B ^ θ) ≤ 2⁻¹ * A + ENNReal.ofReal c' * B := by
  have h1θ : 0 < 1 - θ := by linarith only [hθ1]
  have hb : 0 < 2 * (1 - θ) := by positivity
  set k : ℝ := θ * ((2 * (1 - θ)) ^ (1 - θ) * c) ^ (1 / θ) with hk
  have hk0 : 0 ≤ k := mul_nonneg hθ0.le (Real.rpow_nonneg
    (mul_nonneg (Real.rpow_nonneg hb.le _) hc) _)
  refine ⟨k + 1, by linarith only [hk0], fun A B => ?_⟩
  by_cases hA : A = ∞
  · simp [hA]
  by_cases hB : B = ∞
  · rw [hB]
    have : ENNReal.ofReal (k + 1) * (⊤ : ℝ≥0∞) = ⊤ :=
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith only [hk0])).ne'
    rw [this, add_top]
    exact le_top
  lift A to ℝ≥0 using hA
  lift B to ℝ≥0 using hB
  have hy := ovSup_young_real hθ0 hθ1 hc A.coe_nonneg B.coe_nonneg
  have hk1 : (A : ℝ) / 2 + k * (B : ℝ) ≤ (A : ℝ) / 2 + (k + 1) * B := by
    have := B.coe_nonneg
    nlinarith only [this]
  have hreal : c * ((A : ℝ) ^ (1 - θ) * (B : ℝ) ^ θ) ≤ (A : ℝ) / 2 + (k + 1) * B :=
    hy.trans (by
      have : θ * ((2 * (1 - θ)) ^ (1 - θ) * c) ^ (1 / θ) * (B : ℝ) = k * (B : ℝ) := by rw [hk]
      linarith only [this, hk1])
  have hc' : ENNReal.ofReal c = ((c.toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
  have hkk : ENNReal.ofReal (k + 1) = (((k + 1).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
  have h2 : (2⁻¹ : ℝ≥0∞) = (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv two_ne_zero]; rfl
  rw [hc', hkk, h2, ← ENNReal.coe_rpow_of_nonneg _ (by linarith only [h1θ]),
    ← ENNReal.coe_rpow_of_nonneg _ hθ0.le, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
    ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ hc, Real.coe_toNNReal _ (by linarith only [hk0])]
  simpa [div_eq_inv_mul] using hreal

end IsotropicDrift.UpdateOverlap

end
