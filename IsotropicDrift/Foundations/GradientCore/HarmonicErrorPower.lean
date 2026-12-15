/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow

/-! # The obstacle-volume contribution to the harmonic error -/

public section

namespace IsotropicDrift.Foundations.GradientCore

/-- The fractional-volume estimate of Section 8 gives the
three obstacle terms in the harmonic error of Section 8. -/
theorem harmonic_error_power_le {d : ℕ} (hd : 3 ≤ d) {ω η ρ v : ℝ}
    (hω : 0 ≤ ω) (hω₁ : ω ≤ 1) (hη : 0 ≤ η)
    (hρ : 1 ≤ ρ) (hv : 0 ≤ v)
    (hfrac : ω ≤ η ^ d + (45 / 4 * ρ⁻¹) ^ d + v) :
    ω ^ min (1 / 4 : ℝ) (1 / d) ≤
      2 * (η ^ (1 / 4 : ℝ) + ρ⁻¹ ^ (1 / 4 : ℝ) + v ^ (1 / (4 * d) : ℝ)) := by
  let t : ℝ := 1 / (4 * d)
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htd : (d : ℝ) * t = 1 / 4 := by
    dsimp [t]
    field_simp [ne_of_gt (zero_lt_one.trans_le hd₁)]
  have ht₄ : t ≤ 1 / 4 := by
    calc
      t = 1 * t := (one_mul t).symm
      _ ≤ d * t := mul_le_mul_of_nonneg_right hd₁ ht
      _ = _ := htd
  have ht₁ : t ≤ 1 := ht₄.trans (by norm_num)
  have htm : t ≤ min (1 / 4 : ℝ) (1 / d) := by
    refine le_min ht₄ ((le_div_iff₀ (zero_lt_one.trans_le hd₁)).2 ?_)
    rw [mul_comm, htd]
    norm_num
  have hρi : 0 ≤ ρ⁻¹ := inv_nonneg.mpr (zero_le_one.trans hρ)
  have h45 : (45 / 4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc
      _ ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = _ := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
  have hρ' := pow_nonneg (mul_nonneg (by norm_num : 0 ≤ (45 / 4 : ℝ)) hρi) d
  have hadd := Real.rpow_add_le_add_rpow (add_nonneg (pow_nonneg hη d) hρ') hv ht ht₁
  have hadd' := Real.rpow_add_le_add_rpow (pow_nonneg hη d) hρ' ht ht₁
  calc
    _ ≤ ω ^ t := Real.rpow_le_rpow_of_exponent_ge' hω hω₁ ht htm
    _ ≤ (η ^ d + (45 / 4 * ρ⁻¹) ^ d + v) ^ t := Real.rpow_le_rpow hω hfrac ht
    _ ≤ (η ^ d) ^ t + ((45 / 4 * ρ⁻¹) ^ d) ^ t + v ^ t :=
      hadd.trans (add_le_add_left hadd' _)
    _ = η ^ (1 / 4 : ℝ) + (45 / 4 : ℝ) ^ (1 / 4 : ℝ) *
        ρ⁻¹ ^ (1 / 4 : ℝ) + v ^ t := by
      rw [← Real.rpow_natCast_mul hη, ← Real.rpow_natCast_mul (mul_nonneg (by norm_num) hρi),
        htd, Real.mul_rpow (by norm_num) hρi]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right h45 (Real.rpow_nonneg hρi (1 / 4))
      linarith only [h, Real.rpow_nonneg hη (1 / 4 : ℝ), Real.rpow_nonneg hv t]

end IsotropicDrift.Foundations.GradientCore

end
