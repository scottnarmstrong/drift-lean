/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Hölder's inequality with exponents of total weight at most one

On a probability space, `E ∏ f_i ^ p_i ≤ ∏ (E f_i) ^ p_i` whenever the nonnegative weights
`p_i` sum to at most one (the slack is absorbed by the constant function one). This is the form
of Hölder's inequality used in Section 14, where the weights
`1/2`, `7/16` and `w_j` sum to less than one.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace IsotropicDrift.Moments1

/-- Hölder's inequality for a finite family on a probability space, weights of total at most one. -/
theorem lintegral_prod_pow_le_of_sum_le_one {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {p : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ p i)
    (h1 : ∑ i ∈ s, p i ≤ 1) :
    ∫⁻ a, ∏ i ∈ s, f i a ^ p i ∂μ ≤ ∏ i ∈ s, (∫⁻ a, f i a ∂μ) ^ p i := by
  have key := ENNReal.lintegral_prod_norm_pow_le (μ := μ) (insertNone s)
    (f := fun j : Option ι => Option.elim j (fun _ => (1 : ℝ≥0∞)) (fun i a => f i a))
    (p := fun j : Option ι => Option.elim j (1 - ∑ i ∈ s, p i) p)
    (by
      rintro (_ | i) hi
      · exact aemeasurable_const
      · exact hf i (by simpa using hi))
    (by
      rw [sum_insertNone]
      simp only [Option.elim]
      ring)
    (by
      rintro (_ | i) hi
      · simpa only [Option.elim, sub_nonneg] using h1
      · exact h0 i (by simpa using hi))
  simpa [prod_insertNone] using key

end IsotropicDrift.Moments1

end
