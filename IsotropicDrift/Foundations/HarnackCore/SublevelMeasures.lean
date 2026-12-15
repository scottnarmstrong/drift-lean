/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.Weight
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Weighted measure on the sublevels

The lower volume, logarithmic mean, and comparison of null sets in
Section 9.
-/

public section

open PDE Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

theorem weighted_sublevel_volume {d : ℕ} (hd : 3 ≤ d) {U E A V : Set (Vec d)}
    (hE : MeasurableSet E) (hA : A ⊆ V) (hEsub : E ⊆ U)
    (hV : MeasurableSet V) (hUfin : volume U ≠ ⊤)
    {lam : ℝ} (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    {c : ℝ} (hAc : c ≤ volume.real (A ∩ E)) :
    c ≤ (weightedMeasure U E lam).real V ∧ (weightedMeasure U E lam).real V ≤ volume.real U := by
  let μ := weightedMeasure U E lam
  have hμU := (weightedMeasure_le_and_ge U hE hlam hlam₁ hd).2
  have hVμ : μ V ≤ volume U := by
    refine (Measure.le_iff'.mp hμU V).trans ?_
    rw [Measure.restrict_apply hV]
    exact measure_mono inter_subset_right
  have hVfin := ne_top_of_le_ne_top hUfin hVμ
  have hlow : volume (A ∩ E) ≤ μ V := by
    rw [show μ = weightedMeasure U E lam by rfl, weightedMeasure_eq U hE,
      inter_eq_right.mpr hEsub, Measure.add_apply, Measure.restrict_apply hV]
    exact (measure_mono (inter_subset_inter_left _ hA)).trans le_self_add
  exact ⟨hAc.trans (ENNReal.toReal_mono hVfin hlow), ENNReal.toReal_mono hUfin hVμ⟩

theorem ae_weighted_sublevel_restrict {d : ℕ} (hd : 3 ≤ d) {U E A V : Set (Vec d)}
    (hE : MeasurableSet E) (hA : MeasurableSet A) (hAV : A ⊆ V) (hAU : A ⊆ U)
    {lam : ℝ} (hlam : 0 < lam) (hlam₁ : lam ≤ 1) {p : Vec d → Prop}
    (hp : ∀ᵐ x ∂(weightedMeasure U E lam).restrict V, p x) :
    ∀ᵐ x ∂volume.restrict A, p x := by
  let w := ENNReal.ofReal (lam ^ harnackKappa d)
  have h := (weightedMeasure_le_and_ge U hE hlam hlam₁ hd).1
  have hh : w • volume.restrict A ≤ (weightedMeasure U E lam).restrict V := by
    have he := Measure.restrict_mono (s := A) Subset.rfl h
    rw [Measure.restrict_smul, Measure.restrict_restrict hA, inter_eq_left.mpr hAU] at he
    exact he.trans (Measure.restrict_mono_set _ hAV)
  have hw : w ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hlam _)).ne'
  have hpa : ∀ᵐ x ∂(w • (volume : Measure (Vec d)).restrict A), p x := ae_mono hh hp
  have hn := ae_iff.mp hpa
  rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hn
  exact ae_iff.mpr (hn.resolve_left hw)

theorem log_mean_le_of_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {V B : Set X} (hVB : V ⊆ B) {f : X → ℝ} (hf : IntegrableOn f B μ)
    (hf₀ : ∀ x, 0 ≤ f x) {c C Θ : ℝ} (hc : 0 < c) (hV : c ≤ μ.real V)
    (hC : 0 ≤ C) (hΘ : 0 ≤ Θ) (hint : ∫ x in B, f x ∂μ ≤ C * Θ) :
    (⨍ x in V, f x ∂μ) ≤ (C / c) * Θ := by
  have hI : ∫ x in V, f x ∂μ ≤ C * Θ :=
    (setIntegral_mono_set hf (Filter.Eventually.of_forall hf₀)
      (Filter.Eventually.of_forall hVB)).trans hint
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hI (le_of_lt (hc.trans_le hV))).trans
    ((div_le_div_of_nonneg_left (mul_nonneg hC hΘ) hc hV).trans_eq (by ring))

end IsotropicDrift.Foundations.HarnackCore

end
