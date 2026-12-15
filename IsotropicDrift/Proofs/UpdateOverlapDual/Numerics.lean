/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The real inequalities of the overlap estimate

Section 11. With `e_ov = r^{0.99δ₁} l^{-1/2} d_ν`:
* the cost `C l^{-1} d_ν` of moving the pole is at most `C e_ov` (`div_le_overlap`);
* the error `r^{-0.18τ} l d_ν` of `e.upd.compare` is at most `e_ov` (`err_le_overlap`), as
  `r^{-0.18τ} l^{3/2} ≤ r^{0.99δ₁}`;
* the cost of moving the pole is `K d_ν / l` (`move_cost_le`).
-/

public section

namespace IsotropicDrift.UpdateOverlapDual

/-- `D / l ≤ r^a l^{-1/2} D` for `l ≥ 1`, `r ≥ 1`, `a ≥ 0`. -/
theorem div_le_overlap {R l D a : ℝ} (hR : 1 ≤ R) (hl : 1 ≤ l) (hD : 0 ≤ D) (ha : 0 ≤ a) :
    D / l ≤ R ^ a * l ^ (-(1 / 2 : ℝ)) * D := by
  have h1 : 1 ≤ R ^ a := Real.one_le_rpow hR ha
  have h2 : l⁻¹ ≤ l ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hl0 : 0 < l := by linarith
  have h3 : D / l = l⁻¹ * D := by rw [div_eq_inv_mul]
  rw [h3]
  have : l⁻¹ * D ≤ l ^ (-(1 / 2 : ℝ)) * D := mul_le_mul_of_nonneg_right h2 hD
  have h4 : 0 ≤ l ^ (-(1 / 2 : ℝ)) * D := mul_nonneg (Real.rpow_nonneg hl0.le _) hD
  nlinarith only [this, h1, h4]

/-- `r^c l D ≤ r^b l^{-1/2} D` from `r^c l^{3/2} ≤ r^b`. -/
theorem err_le_overlap {R l D c b : ℝ} (hl : 0 < l) (hD : 0 ≤ D)
    (h : R ^ c * l ^ (3 / 2 : ℝ) ≤ R ^ b) :
    R ^ c * l * D ≤ R ^ b * l ^ (-(1 / 2 : ℝ)) * D := by
  have hm : 0 ≤ l ^ (-(1 / 2 : ℝ)) * D := mul_nonneg (Real.rpow_nonneg hl.le _) hD
  have e : R ^ c * l * D = (R ^ c * l ^ (3 / 2 : ℝ)) * (l ^ (-(1 / 2 : ℝ)) * D) := by
    have : l = l ^ (3 / 2 : ℝ) * l ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hl]; norm_num
    calc R ^ c * l * D = R ^ c * (l ^ (3 / 2 : ℝ) * l ^ (-(1 / 2 : ℝ))) * D := by
          rw [← this]
      _ = _ := by ring
  rw [e]
  calc (R ^ c * l ^ (3 / 2 : ℝ)) * (l ^ (-(1 / 2 : ℝ)) * D)
      ≤ R ^ b * (l ^ (-(1 / 2 : ℝ)) * D) := mul_le_mul_of_nonneg_right h hm
    _ = _ := by ring

/-- **The cost of moving the pole** (Section 11): `C S^{-d} · (2 d S/l²) · C' (17 S + s)^d D/s
≤ 2 d C C' 18^d D / l` for `S = l s`. -/
theorem move_cost_le {S s l D CL Cm : ℝ} {d : ℕ} (hs : 0 < s) (hl : 1 ≤ l) (hS : S = l * s)
    (hD : 0 ≤ D) (hCL : 0 ≤ CL) (hCm : 0 ≤ Cm) :
    CL * S ^ (-(d : ℝ)) * (2 * (d * S / l ^ 2)) * (Cm * (17 * S + s) ^ d * D / s) ≤
      (2 * d * CL * Cm * 18 ^ d) * (D / l) := by
  have hl0 : 0 < l := by linarith
  have hS0 : 0 < S := by rw [hS]; positivity
  have hsS : s ≤ S := by rw [hS]; nlinarith
  have h1 : (17 * S + s) ^ d ≤ 18 ^ d * S ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have h2 : S ^ (-(d : ℝ)) * S ^ d = 1 := by
    rw [Real.rpow_neg hS0.le, Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
  have hA : 0 ≤ CL * Cm * D := mul_nonneg (mul_nonneg hCL hCm) hD
  have hSd : 0 ≤ S ^ (-(d : ℝ)) := Real.rpow_nonneg hS0.le _
  calc CL * S ^ (-(d : ℝ)) * (2 * (d * S / l ^ 2)) * (Cm * (17 * S + s) ^ d * D / s)
      = (CL * Cm * D * (2 * d) * (S / (l ^ 2 * s))) * (S ^ (-(d : ℝ)) * (17 * S + s) ^ d) := by
        field_simp
    _ ≤ (CL * Cm * D * (2 * d) * (S / (l ^ 2 * s))) * (18 ^ d * (S ^ (-(d : ℝ)) * S ^ d)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc S ^ (-(d : ℝ)) * (17 * S + s) ^ d ≤ S ^ (-(d : ℝ)) * (18 ^ d * S ^ d) :=
              mul_le_mul_of_nonneg_left h1 hSd
          _ = _ := by ring
    _ = (2 * d * CL * Cm * 18 ^ d) * (D / l) := by
        rw [h2, hS]
        field_simp

end IsotropicDrift.UpdateOverlapDual

end
