/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SegmentPotentialEstimate
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Linearity and representative independence of segment potentials

Changes on a null set of source points do not affect any
fixed observation point. Finite Riesz potential justifies splitting
and adding the defining product integral.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The segment primitive depends only on the restricted volume
class of the data. This holds pointwise at every observation point. -/
theorem segmentPotential_congr_ae {d : ℕ} {U A : Set (Vec d)} (hU : MeasurableSet U)
    {F G : Vec d → Vec d} (hFG : F =ᵐ[volumeOn U] G) :
    segmentPotential U A F = segmentPotential U A G := by
  have h := (ae_restrict_iff' hU).mp hFG
  have heq : U.indicator F =ᵐ[volume] U.indicator G := by
    filter_upwards [h] with z hz
    by_cases hzu : z ∈ U
    · rw [indicator_of_mem hzu, indicator_of_mem hzu, hz hzu]
    · rw [indicator_of_notMem hzu, indicator_of_notMem hzu]
  obtain ⟨E, hE, hEm, hE₀⟩ := exists_measurable_superset_of_null (ae_iff.mp heq)
  funext x
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν := volume.restrict A
  let γ : Vec d × ℝ → Vec d := fun w => x + w.2 • (w.1 - x)
  have hγ : Measurable γ := by unfold γ; fun_prop
  have hAE : ∀ᵐ y ∂ν, ∀ᵐ s ∂μ, γ (y, s) ∉ E := by
    apply (Measure.ae_ae_comm ((hEm.preimage hγ).compl)).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with s hs
    have hq : Measure.QuasiMeasurePreserving (fun y : Vec d => x + s • (y - x)) volume volume :=
      (measurePreserving_add_left volume x).quasiMeasurePreserving.comp
        ((Measure.quasiMeasurePreserving_smul volume hs.1.ne').comp
          (measurePreserving_add_right volume (-x)).quasiMeasurePreserving)
    have hEn : ∀ᵐ z ∂volume, z ∉ E := by
      rw [ae_iff]
      simpa using hE₀
    exact ae_restrict_of_ae (hq.tendsto_ae hEn)
  unfold segmentPotential
  congr 1
  apply integral_congr_ae
  filter_upwards [hAE] with y hy
  apply integral_congr_ae
  filter_upwards [hy] with s hs
  have H : U.indicator F (γ (y, s)) = U.indicator G (γ (y, s)) :=
    not_not.mp (fun hn => hs (hE hn))
  change vecDot (U.indicator F (γ (y, s))) (y - x) = vecDot (U.indicator G (γ (y, s))) (y - x)
  rw [H]

private theorem vecDot_add_left {d : ℕ} (x y z : Vec d) :
    vecDot (x + y) z = vecDot x z + vecDot y z := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem vecDot_smul_left {d : ℕ} (a : ℝ) (x y : Vec d) :
    vecDot (a • x) y = a * vecDot x y := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Scalar multiplication commutes pointwise with the segment primitive. -/
theorem segmentPotential_smul {d : ℕ} (U A : Set (Vec d)) (a : ℝ)
    (F : Vec d → Vec d) :
    segmentPotential U A (a • F) = a • segmentPotential U A F := by
  have h (q : Vec d) : U.indicator (a • F) q = a • U.indicator F q := by
    by_cases hq : q ∈ U <;> simp [hq]
  funext x
  simp only [segmentPotential, Pi.smul_apply, smul_eq_mul]
  simp_rw [h, vecDot_smul_left, integral_const_mul]
  ring

/-- The segment primitive is additive at an observation point where
both source majorants are finite. -/
theorem segmentPotential_add_of_ne_top {d : ℕ} (hd : 0 < d) {U A : Set (Vec d)}
    (hU : MeasurableSet U) (hA : MeasurableSet A) {D : ℝ} (hD : 0 < D) {x : Vec d}
    (hAx : ∀ y ∈ A, vecEuclideanNorm (x - y) ≤ D)
    {F G : Vec d → Vec d} (hF : Measurable F) (hG : Measurable G)
    (hRF : lintegralRieszOn U (fun z => ENNReal.ofReal (vecEuclideanNorm (F z))) x ≠ ⊤)
    (hRG : lintegralRieszOn U (fun z => ENNReal.ofReal (vecEuclideanNorm (G z))) x ≠ ⊤) :
    segmentPotential U A (F + G) x = segmentPotential U A F x + segmentPotential U A G x := by
  let Df (Y : Vec d → Vec d) (w : Vec d × ℝ) :=
    vecDot (U.indicator Y (x + w.2 • (w.1 - x))) (w.1 - x)
  let μ := (volume.restrict A).prod (volume.restrict (Ioc (0 : ℝ) 1))
  have hFi : Integrable (Df F) μ := integrable_segmentPotential_pair hd hU hA hD hAx hF hRF
  have hGi : Integrable (Df G) μ := integrable_segmentPotential_pair hd hU hA hD hAx hG hRG
  have h : Df (F + G) = Df F + Df G := by
    funext w
    have he (z : Vec d) : U.indicator (F + G) z = U.indicator F z + U.indicator G z := by
      by_cases hz : z ∈ U <;> simp [hz]
    simp only [Df, he, vecDot_add_left, Pi.add_apply]
  have hFGi : Integrable (Df (F + G)) μ := h ▸ hFi.add hGi
  have he (Y : Vec d → Vec d) (hY : Integrable (Df Y) μ) :
      segmentPotential U A Y x = (volume A).toReal⁻¹ * ∫ w, Df Y w ∂μ := by
    unfold segmentPotential
    rw [integral_prod _ hY]
  rw [he _ hFGi, he _ hFi, he _ hGi, h]
  simp_rw [Pi.add_apply]
  rw [integral_add hFi hGi, mul_add]

/-- Differences commute with the segment primitive almost everywhere
on a bounded patch when the data have integrable Euclidean magnitudes. -/
theorem segmentPotential_sub_ae {d : ℕ} (hd : 0 < d) {U A V : Set (Vec d)}
    (hU : MeasurableSet U) (hA : MeasurableSet A) (hV : IsOpenBoundedConvexDomain V)
    (hUV : U ⊆ V) (hAV : A ⊆ V) {D : ℝ} (hVD : HasEuclideanDiameterLE V D) (hD : 0 < D)
    {F G : Vec d → Vec d} (hF : Measurable F) (hG : Measurable G)
    (hFI : IntegrableOn (fun x => vecEuclideanNorm (F x)) U)
    (hGI : IntegrableOn (fun x => vecEuclideanNorm (G x)) U) :
    segmentPotential U A (F - G) =ᵐ[volumeOn U] segmentPotential U A F - segmentPotential U A G := by
  have hR := ae_lintegralRieszOn_ne_top_of_integrable hd hU hV hUV hVD hD hF hFI
  have hR' := ae_lintegralRieszOn_ne_top_of_integrable hd hU hV hUV hVD hD hG hGI
  filter_upwards [hR, hR', ae_restrict_mem hU] with x hx hx' hxU
  have hRN : lintegralRieszOn U (fun z => ENNReal.ofReal (vecEuclideanNorm ((-G) z))) x ≠ ⊤ := by
    simpa only [Pi.neg_apply, vecEuclideanNorm_neg] using hx'
  rw [sub_eq_add_neg, segmentPotential_add_of_ne_top hd hU hA hD
    (fun y hy => hVD (hUV hxU) (hAV hy)) hF hG.neg hx hRN]
  rw [← neg_one_smul ℝ G, segmentPotential_smul, neg_one_smul]
  simp only [Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg]

end IsotropicDrift.Foundations.Bogovskii
