/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SegmentPotentialEstimate
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Averaging correction terms in the scalar annular primitive

An average of order-one potentials has a bound proportional
to the input mass. On the bounded domain the mass itself is bounded
by the Riesz potential at each observation point.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The Riesz potential increases under enlargement of the source set. -/
theorem lintegralRieszOn_mono_set {d : ℕ} {U V : Set (Vec d)} (hUV : U ⊆ V)
    (g : Vec d → ℝ≥0∞) (x : Vec d) : lintegralRieszOn U g x ≤ lintegralRieszOn V g x :=
  lintegral_mono_set hUV

private theorem ae_ne_point {d : ℕ} (hd : 0 < d) (x : Vec d) :
    ∀ᵐ z : Vec d ∂volume, z ≠ x := by
  let i : Fin d := ⟨0, hd⟩
  let : Nontrivial (Vec d) := ⟨⟨0, basisVec i, fun h => by
    have he := congrFun h i
    simp only [Pi.zero_apply, basisVec_apply, eq_self, ite_true, zero_ne_one] at he⟩⟩
  rw [ae_iff]
  have he : {z : Vec d | ¬z ≠ x} = {x} := by ext z; simp
  rw [he, measure_singleton]

/-- Uniform diameter gives a positive lower bound for the kernel
away from the single observation point. -/
theorem lintegral_mass_le_riesz {d : ℕ} (hd : 0 < d) {U V : Set (Vec d)}
    (hU : MeasurableSet U) (hUV : U ⊆ V) {D : ℝ}
    (hVD : HasEuclideanDiameterLE V D) {g : Vec d → ℝ≥0∞}
    (hg : AEMeasurable g (volumeOn U)) {x : Vec d} (hx : x ∈ V) :
    ENNReal.ofReal (D ^ ((1 : ℝ) - d)) * (∫⁻ z in U, g z) ≤ lintegralRieszOn U g x := by
  rw [← lintegral_const_mul'' _ hg]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae (s := U) (ae_ne_point hd x)] with z hz hne
  have hz' : 0 < vecEuclideanNorm (x - z) :=
    (vecEuclideanNorm_nonneg _).lt_of_ne (Ne.symm (fun he => hne.symm
      (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp he))))
  have hpow : (1 : ℝ) - d ≤ 0 := by exact_mod_cast (show (1 : ℤ) - (d : ℤ) ≤ 0 by omega)
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos hz' (hVD hx (hUV hz)) hpow)) _

/-- The integral on an averaging set of a function controlled by the
ambient Riesz potential is bounded by the data mass. -/
theorem enorm_integralAverage_le_riesz_factor {d : ℕ} (hd : 0 < d)
    {U V E : Set (Vec d)} (hU : MeasurableSet U) (hV : IsOpenBoundedConvexDomain V)
    (hUV : U ⊆ V) (hE : MeasurableSet E) (hEU : E ⊆ U) {D : ℝ} (hD : 0 < D)
    (hVD : HasEuclideanDiameterLE V D)
    {g : Vec d → ℝ≥0∞} (hg : AEMeasurable g (volumeOn U)) {u : Vec d → ℝ}
    {C : ℝ≥0∞} (h : ∀ x ∈ E, ‖u x‖ₑ ≤ C * lintegralRieszOn U g x) {x : Vec d} (hx : x ∈ V) :
    ‖integralAverage E u‖ₑ ≤
      (ENNReal.ofReal (volume E).toReal⁻¹ * C *
        (∫⁻ z in euclideanBall (0 : Vec d) (D + 1),
          ENNReal.ofReal (vecEuclideanNorm z ^ ((1 : ℝ) - d))) *
        (ENNReal.ofReal (D ^ ((1 : ℝ) - d)))⁻¹) * lintegralRieszOn U g x := by
  let g' := hg.mk g
  have hgg : ∀ x, lintegralRieszOn U g x = lintegralRieszOn U g' x :=
    lintegralRieszOn_congr_ae hg.ae_eq_mk
  have H := lintegral_lintegralRieszOn_le_of_subset hU hV hUV hVD hD.le hg.measurable_mk
  have hl : (∫⁻ y in U, lintegralRieszOn U g y) ≤
      (∫⁻ z in euclideanBall (0 : Vec d) (D + 1),
        ENNReal.ofReal (vecEuclideanNorm z ^ ((1 : ℝ) - d))) * ∫⁻ z in U, g z := by
    simp_rw [hgg]
    rw [lintegral_congr_ae hg.ae_eq_mk]
    exact H
  let B := ENNReal.ofReal (D ^ ((1 : ℝ) - d))
  have hB0 : B ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hD _)).ne'
  have hBt : B ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm := mul_le_mul_right (lintegral_mass_le_riesz hd hU hUV hVD hg hx) B⁻¹
  rw [ENNReal.inv_mul_cancel_left hB0 hBt] at hm
  unfold integralAverage
  rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  refine (mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _).trans ?_
  refine (mul_le_mul_right (setLIntegral_mono' hE h) _).trans ?_
  rw [lintegral_const_mul _ (measurable_lintegralRieszOn U hg), ← mul_assoc]
  let K := ∫⁻ z in euclideanBall (0 : Vec d) (D + 1),
    ENNReal.ofReal (vecEuclideanNorm z ^ ((1 : ℝ) - d))
  let A := ENNReal.ofReal (volume E).toReal⁻¹ * C
  change A * (∫⁻ y in E, lintegralRieszOn U g y) ≤
    (A * K * B⁻¹) * lintegralRieszOn U g x
  rw [mul_assoc (A * K), mul_assoc A K]
  calc
    A * (∫⁻ y in E, lintegralRieszOn U g y) ≤ A * (K * ∫⁻ z in U, g z) :=
      mul_le_mul_right ((lintegral_mono_set hEU).trans hl) A
    _ ≤ A * (K * (B⁻¹ * lintegralRieszOn U g x)) :=
      mul_le_mul_right (mul_le_mul_right hm K) A

end IsotropicDrift.Foundations.Bogovskii
