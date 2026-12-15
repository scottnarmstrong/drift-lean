/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.AffineVolume
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Mean redistribution across overlapping patches

Section 2 of an earlier version and Section 10 of an earlier version.
The same two linear formulas split a mean-zero datum at every
exponent, as required by the mixed-exponent annular lift.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- First datum in the split, with its mass subtracted on the overlap. -/
@[expose] noncomputable def overlapSplitLeft {d : ℕ} (U : Set (Vec d))
    (θ f : Vec d → ℝ) : Vec d → ℝ :=
  U.indicator f - (∫ x in U, f x) • θ

/-- Second datum in the split, with the same mass added on the overlap. -/
@[expose] noncomputable def overlapSplitRight {d : ℕ} (U V : Set (Vec d))
    (θ f : Vec d → ℝ) : Vec d → ℝ :=
  (V \ U).indicator f + (∫ x in U, f x) • θ

/-- The two overlap pieces are supported in their assigned regions,
keep zero mean, and add to the datum on the union. -/
theorem overlapSplit_properties {d : ℕ} {U V : Set (Vec d)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) {θ f : Vec d → ℝ}
    (hθ : Integrable θ) (hf : Integrable f)
    (hθone : ∫ x, θ x = 1)
    (hθs : ∀ x ∉ U ∩ V, θ x = 0) (hfs : ∀ x ∉ U ∪ V, f x = 0)
    (hfzero : ∫ x, f x = 0) :
    (∀ x ∉ U, overlapSplitLeft U θ f x = 0) ∧
    (∀ x ∉ V, overlapSplitRight U V θ f x = 0) ∧
    overlapSplitLeft U θ f + overlapSplitRight U V θ f = f ∧
    (∫ x, overlapSplitLeft U θ f x) = 0 ∧
    (∫ x, overlapSplitRight U V θ f x) = 0 := by
  have hsub : MeasurableSet (V \ U) := hV.diff hU
  have hiU := hf.integrableOn.integrable_indicator hU
  have hiV := hf.integrableOn.integrable_indicator hsub
  let m := ∫ x in U, f x
  have ht : Integrable (m • θ) := by
    change Integrable (fun x => m * θ x) volume
    exact hθ.const_mul m
  have hsum : overlapSplitLeft U θ f + overlapSplitRight U V θ f = f := by
    funext x
    simp only [overlapSplitLeft, overlapSplitRight, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      sub_add_add_cancel]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, indicator_of_notMem (fun h => h.2 hxU), add_zero]
    · by_cases hxV : x ∈ V
      · have hxVU : x ∈ V \ U := ⟨hxV, hxU⟩
        rw [indicator_of_notMem hxU, indicator_of_mem hxVU, zero_add]
      · have hxVU : x ∉ V \ U := fun h => hxV h.1
        rw [indicator_of_notMem hxU, indicator_of_notMem hxVU, add_zero,
          hfs _ (fun h => h.elim hxU hxV)]
  have hleft : (∫ x, overlapSplitLeft U θ f x) = 0 := by
    change (∫ x, U.indicator f x - (m • θ) x) = 0
    rw [integral_sub hiU ht, integral_indicator hU]
    have he : (∫ x, (m • θ) x) = m := by
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hθone, mul_one]
    rw [he]
    exact sub_self m
  have hright : (∫ x, overlapSplitRight U V θ f x) = 0 := by
    have hiL : Integrable (overlapSplitLeft U θ f) := hiU.sub ht
    have hiR : Integrable (overlapSplitRight U V θ f) := hiV.add ht
    rw [← hsum] at hfzero
    change (∫ x, overlapSplitLeft U θ f x + overlapSplitRight U V θ f x) = 0 at hfzero
    rw [integral_add hiL hiR, hleft, zero_add] at hfzero
    exact hfzero
  refine ⟨?_, ?_, hsum, hleft, hright⟩
  · intro x hx
    simp only [overlapSplitLeft, Pi.sub_apply, Pi.smul_apply, indicator_of_notMem hx,
      hθs x (fun h => hx h.1), smul_zero, sub_zero]
  · intro x hx
    have hxVU : x ∉ V \ U := fun h => hx h.1
    simp only [overlapSplitRight, Pi.add_apply, Pi.smul_apply, indicator_of_notMem hxVU,
      hθs x (fun h => hx h.2), smul_zero, add_zero]

/-- Both split formulas have a common (L^p) estimate. The maps in
the formula depend only on the patch and the overlap density. -/
theorem eLpNorm_overlapSplit_le {d : ℕ} {U V : Set (Vec d)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {θ f : Vec d → ℝ} (hf : Integrable f) (hfLp : MemLp f p volume) :
    let C := 1 + volume U ^ (1 - 1 / p.toReal) * eLpNorm θ p volume
    eLpNorm (overlapSplitLeft U θ f) p volume ≤ C * eLpNorm f p volume ∧
      eLpNorm (overlapSplitRight U V θ f) p volume ≤ C * eLpNorm f p volume := by
  let m := ∫ x in U, f x
  have hm : ‖m‖ₑ ≤
      eLpNorm f p volume * volume U ^ (1 - 1 / p.toReal) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable.restrict]
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U) hp
      hfLp.aestronglyMeasurable.restrict
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at h
    exact h.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
  have hterm : eLpNorm (m • θ) p volume ≤
      (volume U ^ (1 - 1 / p.toReal) * eLpNorm θ p volume) * eLpNorm f p volume := by
    rw [eLpNorm_const_smul]
    exact (mul_le_mul_left hm _).trans_eq (by ring)
  have hiU : eLpNorm (U.indicator f) p volume ≤ eLpNorm f p volume := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hU]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hiV : eLpNorm ((V \ U).indicator f) p volume ≤ eLpNorm f p volume := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hV.diff hU)]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  refine ⟨(eLpNorm_sub_le hp).trans ?_, (eLpNorm_add_le hp).trans ?_⟩
  · exact (add_le_add hiU hterm).trans_eq (by rw [add_mul, one_mul])
  · exact (add_le_add hiV hterm).trans_eq (by rw [add_mul, one_mul])

end IsotropicDrift.Foundations.Bogovskii
