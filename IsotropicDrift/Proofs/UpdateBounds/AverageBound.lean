/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The mean of a bounded function over a set of finite measure
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

/-- `|⨍_s f| ≤ B` when `|f| ≤ B` a.e. on the set `s` of finite measure. -/
theorem abs_setAverage_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    {f : X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hfin : μ s < ⊤)
    (hae : ∀ᵐ x ∂μ.restrict s, |f x| ≤ B) :
    |(⨍ x in s, f x ∂μ)| ≤ B := by
  have hint := norm_setIntegral_le_of_norm_le_const_ae (f := f) (C := B) hfin
    (hae.mono fun x hx => by rwa [Real.norm_eq_abs])
  rw [setAverage_eq, smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg measureReal_nonneg]
  rw [Real.norm_eq_abs] at hint
  rcases (measureReal_nonneg (μ := μ) (s := s)).eq_or_lt with h0 | hpos
  · rw [← h0]
    simpa using hB
  · rw [inv_mul_le_iff₀ hpos]
    linarith only [hint]

/-- `‖f‖_{L^∞(μ)} ≤ A` gives `|f| ≤ A` almost everywhere. -/
theorem ae_abs_le_of_eLpNorm_top_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : eLpNorm f ⊤ μ ≤ ENNReal.ofReal A) :
    ∀ᵐ x ∂μ, |f x| ≤ A := by
  have hm : AEStronglyMeasurable f μ := by
    by_contra hm
    have : eLpNorm f ⊤ μ = ⊤ := by simp [eLpNorm, hm]
    rw [this] at h
    exact absurd h (by simp)
  rw [eLpNorm_exponent_top hm] at h
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal_iff hA).mp ((ofReal_norm (f x)).le.trans (hx.trans h))

end IsotropicDrift.Construction

end
