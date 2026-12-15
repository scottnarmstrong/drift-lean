/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SeparatedProb.Specializations
import IsotropicDrift.Foundations.Params.Exponents

/-! # The separated intensity bound with the dimensional inequality discharged -/

public section

namespace IsotropicDrift.SeparatedProb

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem intensity_dimension_bound (hd : 3 ≤ d) (hα : 1 < α) :
    1 + 2.33 * (d : ℝ) ≤ (K.upsilon α : ℝ) * K.delta1 α / 8 := by
  have hb := K.upsilon_bounds hd hα
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  linarith only [hd', hb.2.1, hb.2.2.1]

/-- Numeric step of Section 14, using the cardinality bound from that line.
The threshold can depend on the failure-bound constant and the paper parameters. -/
theorem separated_intensity_bound_of_parameters (C : ℝ) (hC : 0 ≤ C) (hd : 3 ≤ d) (hα : 1 < α) :
    ∃ M : ℕ, ∀ (S : ScaleParameters K α), M ≤ S.mBase → ∀ (u h n : ℕ),
      h < u → u - 9 ≤ h → (n : ℝ) ≤ (62 * S.r u) ^ d →
      (n : ℝ) * (Real.exp (-(S.m h : ℝ) ^ 2) +
        C * (2 : ℝ) ^ K.upsilon α * S.r h ^ ((d : ℝ) - K.upsilon α * K.delta1 α)) ≤
      S.r h ^ (-(7 * ((K.upsilon α : ℝ) * K.delta1 α)) / 8) := by
  exact separated_intensity_bound C hC hd hα (intensity_dimension_bound hd hα)

/-- The separated intensity bound with the geometric premise of Section 14 and Section 10. -/
theorem separated_intensity_in_cube_of_parameters {K : DimensionalConstants d} {α : ℝ}
    (C : ℝ) (hC : 0 ≤ C) (hd : 3 ≤ d) (hα : 1 < α) :
    ∃ M : ℕ, ∀ (S : ScaleParameters K α), M ≤ S.mBase → ∀ (u h : ℕ),
      h < u → u - 9 ≤ h → ∀ (z : Fin d → ℤ) (A : Finset (Fin d → ℤ)),
      (∀ w ∈ A, latticePoint w ∈ cube (latticePoint z) (61 * S.r u)) →
      (A.card : ℝ) * (Real.exp (-(S.m h : ℝ) ^ 2) +
        C * (2 : ℝ) ^ K.upsilon α * S.r h ^ ((d : ℝ) - K.upsilon α * K.delta1 α)) ≤
      S.r h ^ (-(7 * ((K.upsilon α : ℝ) * K.delta1 α)) / 8) := by
  exact separated_intensity_in_cube C hC hd hα (intensity_dimension_bound hd hα)

end IsotropicDrift.SeparatedProb
