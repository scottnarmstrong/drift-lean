/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SegmentPotential

/-!
# The local segment potential as an integrable linear operation

For the Bogovskiĭ operators and Section 7 of an earlier version. The Riesz bound controls
absolute convergence of the product integrals, and gives an (L^1)
norm bound on bounded patches.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private noncomputable def segmentPotentialIntegrand {d : ℕ} (U : Set (Vec d))
    (Y : Vec d → Vec d) (x y : Vec d) (s : ℝ) : ℝ :=
  vecDot (U.indicator Y (x + s • (y - x))) (y - x)

private theorem measurable_segmentPotentialIntegrand {d : ℕ} {U : Set (Vec d)}
    (hU : MeasurableSet U) {Y : Vec d → Vec d} (hY : Measurable Y) :
    Measurable (fun w : Vec d × (Vec d × ℝ) => segmentPotentialIntegrand U Y w.1 w.2.1 w.2.2) := by
  have h := hY.indicator hU
  unfold segmentPotentialIntegrand vecDot
  fun_prop

/-- The segment primitive of a measurable input is measurable. -/
theorem measurable_segmentPotential {d : ℕ} {U A : Set (Vec d)} (hU : MeasurableSet U)
    {Y : Vec d → Vec d} (hY : Measurable Y) : Measurable (segmentPotential U A Y) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let F : (Vec d × Vec d) × ℝ → ℝ := fun q => segmentPotentialIntegrand U Y q.1.1 q.1.2 q.2
  have hF : Measurable F := by
    have h := hY.indicator hU
    unfold F segmentPotentialIntegrand vecDot
    fun_prop
  have hS : StronglyMeasurable (fun q : Vec d × Vec d => ∫ s, F (q, s) ∂μ) :=
    hF.stronglyMeasurable.integral_prod_right' (ν := μ)
  have hA : StronglyMeasurable (fun x : Vec d => ∫ y in A, ∫ s, F ((x, y), s) ∂μ) :=
    hS.integral_prod_right' (ν := volume.restrict A)
  exact hA.measurable.const_mul _

/-- The bounded-domain Riesz estimate applies to a measurable subset
of a convex domain with the same enclosing-domain constant. -/
theorem lintegral_lintegralRieszOn_le_of_subset {d : ℕ} {U V : Set (Vec d)}
    (hU : MeasurableSet U) (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V)
    {D : ℝ} (hVD : HasEuclideanDiameterLE V D) (hD : 0 ≤ D) {g : Vec d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in U, lintegralRieszOn U g x) ≤
      (∫⁻ z in euclideanBall (0 : Vec d) (D + 1),
        ENNReal.ofReal (vecEuclideanNorm z ^ ((1 : ℝ) - d))) * ∫⁻ z in U, g z := by
  have he (x : Vec d) : lintegralRieszOn U g x = lintegralRieszOn V (U.indicator g) x := by
    unfold lintegralRieszOn
    rw [show (fun z => ENNReal.ofReal (vecEuclideanNorm (x - z) ^ ((1 : ℝ) - d)) * U.indicator g z) =
      U.indicator (fun z => ENNReal.ofReal (vecEuclideanNorm (x - z) ^ ((1 : ℝ) - d)) * g z) by
        funext z
        by_cases hz : z ∈ U
        · simp only [indicator_of_mem hz]
        · simp only [indicator_of_notMem hz, mul_zero]]
    rw [lintegral_indicator hU, Measure.restrict_restrict hU, inter_eq_left.mpr hUV]
  simp_rw [he]
  refine (lintegral_mono_fn' (Measure.restrict_mono_set volume hUV) (fun _ => le_rfl)).trans ?_
  have H := lintegral_lintegralRieszOn_le hV hVD hD (hg.indicator hU).aemeasurable
  rw [lintegral_indicator hU, Measure.restrict_restrict hU, inter_eq_left.mpr hUV] at H
  exact H

/-- The primitive is (L^1)-bounded when the patch and its averaging
set lie in a bounded convex domain. -/
theorem eLpNorm_segmentPotential_one_le {d : ℕ} (hd : 0 < d) {U A V : Set (Vec d)}
    (hU : MeasurableSet U) (hA : MeasurableSet A) (hV : IsOpenBoundedConvexDomain V)
    (hUV : U ⊆ V) (hAV : A ⊆ V) {D : ℝ} (hVD : HasEuclideanDiameterLE V D) (hD : 0 < D)
    {Y : Vec d → Vec d} (hY : Measurable Y) :
    eLpNorm (segmentPotential U A Y) 1 (volumeOn U) ≤
      (ENNReal.ofReal ((volume A).toReal⁻¹ * (D ^ d / d)) *
        (∫⁻ z in euclideanBall (0 : Vec d) (D + 1),
          ENNReal.ofReal (vecEuclideanNorm z ^ ((1 : ℝ) - d)))) *
      eLpNorm (fun x => vecEuclideanNorm (Y x)) 1 (volumeOn U) := by
  let g := fun z => ENNReal.ofReal (vecEuclideanNorm (Y z))
  have hg : Measurable g := (measurable_vecEuclideanNorm.comp hY).ennreal_ofReal
  have hNorm : eLpNorm (fun x => vecEuclideanNorm (Y x)) 1 (volumeOn U) = ∫⁻ z in U, g z := by
    have hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (Y x)) (volumeOn U) :=
      (measurable_vecEuclideanNorm.comp hY).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm hm]
    apply lintegral_congr
    intro z
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
  rw [eLpNorm_one_eq_lintegral_enorm (measurable_segmentPotential hU hY).aestronglyMeasurable,
    hNorm, mul_assoc]
  refine (setLIntegral_mono' hU (fun x hx => enorm_segmentPotential_le_riesz hd hU hA hD
    (fun y hy => hVD (hUV hx) (hAV hy)) hY)).trans ?_
  rw [lintegral_const_mul _ (measurable_lintegralRieszOn U hg.aemeasurable)]
  exact mul_le_mul_right (lintegral_lintegralRieszOn_le_of_subset hU hV hUV hVD hD.le hg) _

/-- When the Riesz majorant is finite, the defining segment integral
is absolutely integrable in the product measure. -/
theorem integrable_segmentPotential_pair {d : ℕ} (hd : 0 < d) {U A : Set (Vec d)}
    (hU : MeasurableSet U) (hA : MeasurableSet A) {D : ℝ} (hD : 0 < D) {x : Vec d}
    (hAx : ∀ y ∈ A, vecEuclideanNorm (x - y) ≤ D) {Y : Vec d → Vec d} (hY : Measurable Y)
    (hR : lintegralRieszOn U (fun z => ENNReal.ofReal (vecEuclideanNorm (Y z))) x ≠ ⊤) :
    Integrable (fun q : Vec d × ℝ =>
      vecDot (U.indicator Y (x + q.2 • (q.1 - x))) (q.1 - x))
      ((volume.restrict A).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  let f := fun q : Vec d × ℝ => segmentPotentialIntegrand U Y x q.1 q.2
  have hf : Measurable f := by
    have hg : Measurable (fun q : Vec d × ℝ => (x, (q.1, q.2))) :=
      measurable_const.prodMk measurable_id
    have h := (measurable_segmentPotentialIntegrand hU hY).comp hg
    simpa only [Function.comp_def, f] using h
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  change (∫⁻ q, ‖f q‖ₑ ∂((volume.restrict A).prod (volume.restrict (Ioc (0 : ℝ) 1)))) < ⊤
  rw [lintegral_prod _ hf.enorm.aemeasurable]
  exact (lintegral_segmentPotential_integrand_le_riesz hd hU hA hD hAx hY).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR.lt_top)

/-- On bounded patches the Riesz majorant is finite at almost every
point for integrable data. -/
theorem ae_lintegralRieszOn_ne_top_of_integrable {d : ℕ} (hd : 0 < d) {U V : Set (Vec d)}
    (hU : MeasurableSet U) (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V)
    {D : ℝ} (hVD : HasEuclideanDiameterLE V D) (hD : 0 < D)
    {Y : Vec d → Vec d} (hY : Measurable Y)
    (hI : IntegrableOn (fun x => vecEuclideanNorm (Y x)) U) :
    ∀ᵐ x ∂volumeOn U, lintegralRieszOn U (fun z => ENNReal.ofReal (vecEuclideanNorm (Y z))) x ≠ ⊤ := by
  let g := fun z => ENNReal.ofReal (vecEuclideanNorm (Y z))
  have hg : Measurable g := (measurable_vecEuclideanNorm.comp hY).ennreal_ofReal
  have hmass : (∫⁻ z in U, g z) < ⊤ := hI.lintegral_lt_top
  have hB := (lintegral_lintegralRieszOn_le_of_subset hU hV hUV hVD hD.le hg).trans_lt
    (ENNReal.mul_lt_top (lintegral_riesz_kernel_euclideanBall_lt_top hd (by positivity)) hmass)
  exact ae_lt_top (measurable_lintegralRieszOn U hg.aemeasurable) hB.ne |>.mono fun _ hx => hx.ne

end IsotropicDrift.Foundations.Bogovskii
