/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Scale comparisons in the affine estimate

The fill radius is paid for by the strip parameter, and the short grid length
is controlled by the geometric mean of the grid and cube lengths
(Section 11).
-/

public section

namespace IsotropicDrift.Foundations.ConstitutiveCore

/-- The length inequalities in Section 11, including the zero-hole convention
for `θ`. They preserve the half-power of the ellipticity floor. -/
theorem constitutive_comparison_scales {u l H' lam : ℝ} (hu : 0 ≤ u) (hul : u ≤ l)
    (hl : 0 < l) (hlH : l ≤ H') (hlam : 0 < lam) :
    let θ := if u = 0 then 0 else lam ^ (-(1 / 2 : ℝ)) * ((1 + u) / l) ^ (1 / 2 : ℝ)
    0 ≤ θ ∧
      u * lam ^ (-(1 / 2 : ℝ)) ≤ H' * θ ∧
      u ≤ H' * (l / H') ^ (1 / 2 : ℝ) ∧
      l ≤ H' * (l / H') ^ (1 / 2 : ℝ) ∧
      Real.sqrt (l * H') = H' * (l / H') ^ (1 / 2 : ℝ) := by
  intro θ
  have hH := hl.trans_le hlH
  have hr := Real.rpow_nonneg hlam.le (-(1 / 2 : ℝ))
  have hs : Real.sqrt (l * H') = H' * (l / H') ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hl.le, Real.sqrt_mul hl.le]
    have hn := Real.sqrt_ne_zero'.mpr hH
    field_simp [hn]
    exact Real.sq_sqrt hH.le
  have hl' : l ≤ Real.sqrt (l * H') := (Real.le_sqrt hl.le (mul_nonneg hl.le hH.le)).mpr
    (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hlH hl.le)
  refine ⟨?_, ?_, hul.trans (hl'.trans_eq hs), hl'.trans_eq hs, hs⟩
  · dsimp only [θ]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hr (Real.rpow_nonneg (div_nonneg (by linarith only [hu]) hl.le) _)
  · by_cases h0 : u = 0
    · simp only [θ, h0, ite_true, zero_mul, mul_zero, le_refl]
    have h : u ^ 2 ≤ l ^ 2 * ((1 + u) / l) := by
      calc
        _ ≤ l * u := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hul hu
        _ ≤ l * (1 + u) := mul_le_mul_of_nonneg_left (by linarith only) hl.le
        _ = _ := by field_simp
    have hu' : u ≤ l * Real.sqrt ((1 + u) / l) := by
      have hdiv : 0 ≤ (1 + u) / l := div_nonneg (by linarith only [hu]) hl.le
      apply le_of_sq_le_sq _ (mul_nonneg hl.le (Real.sqrt_nonneg _))
      rwa [mul_pow, Real.sq_sqrt hdiv]
    have hup := hu'.trans (mul_le_mul_of_nonneg_right hlH (Real.sqrt_nonneg _))
    simp only [θ, h0, ite_false, ← Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_right hup hr).trans_eq (by ring)

end IsotropicDrift.Foundations.ConstitutiveCore
