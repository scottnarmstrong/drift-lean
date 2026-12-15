/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.Iteration
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Level measures and seminorms

The critical seminorm controls a constant lower bound on a superlevel set.
A sequence of levels strictly above the terminal cutoff suffices to recover
the almost-everywhere bound at the cutoff.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Truncation

/-- A constant lower bound on a measurable subset gives a lower bound for the
plain Lebesgue seminorm. -/
theorem const_mul_measure_rpow_le_toReal_eLpNorm {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    {w : X → ℝ} {S : Set X} (hw : MemLp w p μ)
    {k : ℝ} (hk : 0 ≤ k) (hlower : ∀ᵐ x ∂μ.restrict S, k ≤ w x) :
    k * (μ S).toReal ^ (1 / p.toReal) ≤ (eLpNorm w p μ).toReal := by
  have hle : eLpNorm (fun _ : X => k) p (μ.restrict S) ≤ eLpNorm w p μ := by
    refine (eLpNorm_mono_ae aestronglyMeasurable_const ?_).trans
      (eLpNorm_mono_measure w Measure.restrict_le_self)
    filter_upwards [hlower] with x hx
    simpa only [Real.norm_of_nonneg hk, Real.norm_of_nonneg (hk.trans hx)] using hx
  have h := ENNReal.toReal_mono hw.eLpNorm_ne_top hle
  rwa [eLpNorm_const' k hp hp', Measure.restrict_apply_univ, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, Real.enorm_eq_ofReal hk, ENNReal.toReal_ofReal hk] at h

/-- Almost-everywhere upper bounds at all levels strictly above `k` give the
same bound at `k`. -/
theorem ae_le_of_forall_gt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {k : ℝ} (h : ∀ t > k, ∀ᵐ x ∂μ, f x ≤ t) :
    ∀ᵐ x ∂μ, f x ≤ k := by
  have hseq (n : ℕ) : ∀ᵐ x ∂μ, f x ≤ k + 1 / ((n : ℝ) + 1) :=
    h _ (lt_add_of_pos_right _ (by positivity))
  filter_upwards [ae_all_iff.mpr hseq] with x hx
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (f x - k))
  have hpos := sub_pos.mpr hlt
  have hn' : 1 / (f x - k) < (n : ℝ) + 1 := by linarith only [hn]
  have hsmall : 1 / ((n : ℝ) + 1) < f x - k :=
    (div_lt_iff₀ (by positivity)).2 (by
      have := (div_lt_iff₀ hpos).1 hn'
      rwa [mul_comm])
  linarith only [hsmall, hx n]

end IsotropicDrift.Foundations.Truncation
