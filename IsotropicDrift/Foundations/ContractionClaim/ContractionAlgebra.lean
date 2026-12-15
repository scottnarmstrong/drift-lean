/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.Rearrange
import Mathlib.Tactic.Linarith

/-! # Assembly of the variance and mean bounds

The paper, Section 10.
Divide the variance identity by the load energy factor σ/2 and use the
smallness of the contrast and reciprocal scale.
-/

public section

namespace IsotropicDrift.Foundations.ContractionClaim

/-- The variance identity and the mean and fluctuation bounds imply the
contraction inequality with C₁ = C + 2. -/
theorem contraction_of_paired_bounds {C σ D E T ξ ξ₁ L P mSq : ℝ}
    (hC : 1 ≤ C) (hσ : 1 / 2 ≤ σ)
    (hD : 0 ≤ D) (hE : E ≤ D) (hξ : 0 ≤ ξ) (hξ₁ : 0 ≤ ξ₁)
    (hP : P ≤ C * (σ / 2 * (D - E) + (ξ + L⁻¹ ^ 2) * (σ / 2 * E)))
    (hm : mSq ≤ 1 / 2 * (T - D) ^ 2 + σ * ξ₁ * D)
    (hv : σ / 2 * D = 1 / 2 * P + mSq)
    (hsmall : (C + 2) * (ξ + ξ₁) ≤ 1 / 4)
    (hscale : (C + 2) * L⁻¹ ^ 2 ≤ 1 / 4) :
    E ≤ (1 - 2 * (1 / (4 * (C + 2)))) * D + 2 * (T - D) ^ 2 := by
  have hσpos : 0 < σ := lt_of_lt_of_le (by norm_num) hσ
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hcoef : 0 ≤ ξ + L⁻¹ ^ 2 := add_nonneg hξ (sq_nonneg _)
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (half_pos hσpos).le) hcoef
  have hmax := hP.trans (mul_le_mul_of_nonneg_left (add_le_add_right he _) hc)
  have hVar : D ≤ C / 2 * (D - E) + (C / 2 * (ξ + L⁻¹ ^ 2) + 2 * ξ₁) * D +
      2 * (T - D) ^ 2 := by
    have hsq := mul_le_mul_of_nonneg_right hσ (sq_nonneg (T - D))
    apply le_of_mul_le_mul_left _ (half_pos hσpos)
    ring_nf at hmax hm hv hsq ⊢
    linarith only [hmax, hm, hv, hsq]
  have hC₁ : 1 ≤ C + 2 := by linarith only [hC]
  apply deficit_le_of_fluctuation_bound hC₁ hD hsmall hscale
  refine hVar.trans ?_
  have hfirst := mul_le_mul_of_nonneg_right (show C / 2 ≤ C + 2 by linarith only [hC])
    (sub_nonneg.mpr hE)
  have hl := mul_le_mul_of_nonneg_right (show C / 2 ≤ C + 2 by linarith only [hC]) hcoef
  have hr := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ C + 2 by linarith only [hC]) hξ₁
  have hsmall' : C / 2 * (ξ + L⁻¹ ^ 2) + 2 * ξ₁ ≤ (C + 2) * (ξ + ξ₁ + L⁻¹ ^ 2) := by
    rw [show ξ + ξ₁ + L⁻¹ ^ 2 = ξ + L⁻¹ ^ 2 + ξ₁ by ring,
      mul_add (C + 2) (ξ + L⁻¹ ^ 2) ξ₁]
    exact add_le_add hl hr
  exact add_le_add_left (add_le_add hfirst (mul_le_mul_of_nonneg_right hsmall' hD)) _

end IsotropicDrift.Foundations.ContractionClaim

end
