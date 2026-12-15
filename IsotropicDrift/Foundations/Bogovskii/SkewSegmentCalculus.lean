/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.WeakDivergence
import PDEFoundation.PDE.DGNM.ScalingMeasure
import PDEFoundation.Sobolev.ClassicalGradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Integration by parts along the skew homotopy segments

For the Bogovskiĭ operators and Section 4 of an earlier version. Time integration produces the source
trace and a segment-average term. Solenoidality gives precisely the
segment-average term in the opposite skew summand.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- For compact smooth tests, the time weight removes the centre
endpoint and leaves the source endpoint and an unweighted average. -/
theorem integral_one_sub_smul_fderiv_segment {d : ℕ}
    (φ : WeakTestFunction (univ : Set (Vec d))) (z y : Vec d) :
    (∫ s in Ioc (0 : ℝ) 1, (1 - s) * ∑ i, (y i - z i) *
      φ.partialDeriv i (z + s • (y - z))) =
      -φ z + ∫ s in Ioc (0 : ℝ) 1, φ (z + s • (y - z)) := by
  let γ := fun s : ℝ => z + s • (y - z)
  let G := fun s => (fderiv ℝ φ.toFun (γ s)) (y - z)
  have hγ (s : ℝ) : HasDerivAt γ (y - z) s := by
    simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id s).smul_const (y - z)).const_add z
  have hφγ (s : ℝ) : HasDerivAt (φ.toFun ∘ γ) (G s) s :=
    (φ.contDiff.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hh : Continuous γ := by
    dsimp only [γ]
    fun_prop
  have h₁ : ContDiff ℝ 1 φ.toFun := φ.contDiff.of_le (by simp)
  have hG : Continuous G :=
    ((h₁.continuous_fderiv one_ne_zero).comp hh)
      |>.clm_apply continuous_const
  have hwt (s : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    have he : ((fun _ : ℝ => (1 : ℝ)) - id) = (fun t : ℝ => 1 - t) := rfl
    rw [he, zero_sub] at h
    exact h
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (u := fun s : ℝ => 1 - s) (u' := fun _ => -1)
    (continuous_const.sub continuous_id).continuousOn (φ.contDiff.continuous.comp hh).continuousOn
    (fun s _ => hwt s) (fun s _ => hφγ s) (continuous_const.intervalIntegrable _ _) (hG.intervalIntegrable _ _)
  simp only [Function.comp_apply, γ, sub_self, one_smul, add_sub_cancel, zero_smul, add_zero,
    zero_mul, sub_zero, one_mul, zero_sub, neg_one_mul,
    intervalIntegral.integral_of_le zero_le_one] at he
  have hG' (s : ℝ) : G s = ∑ i, (y i - z i) * φ.partialDeriv i (γ s) := by
    rw [show G s = vecDot (classicalGradient φ.toFun (γ s)) (y - z) from
      fderiv_apply_eq_vecDot_classicalGradient _ _ _]
    rw [vecDot_comm]
    rfl
  simp_rw [hG'] at he
  change _ = -φ z - ∫ s in Ioc (0 : ℝ) 1, -(φ (γ s)) at he
  simp only [integral_neg, sub_neg_eq_add] at he
  exact he

private noncomputable def sourceTest {d : ℕ} (φ : WeakTestFunction (univ : Set (Vec d)))
    (y : Vec d) (j : Fin d) {s : ℝ} (hs : s < 1) : WeakTestFunction (univ : Set (Vec d)) where
  toFun z := (y j - z j) * φ (z + s • (y - z))
  contDiff := by
    have h := φ.contDiff
    fun_prop
  hasCompactSupport := by
    have hEq : (fun z => φ (z + s • (y - z))) = φ.toFun ∘ DGNM.affineScale (s • y) (sub_pos.mpr hs).ne' := by
      funext z
      rw [Function.comp_apply, DGNM.affineScale_apply]
      congr 1
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hc : HasCompactSupport (fun z => φ (z + s • (y - z))) := by
      rw [hEq]
      exact φ.hasCompactSupport.comp_homeomorph _
    exact hc.mul_left (f := fun z : Vec d => y j - z j)
  tsupport_subset := subset_univ _

private theorem sourceTest_partialDeriv {d : ℕ} (φ : WeakTestFunction (univ : Set (Vec d)))
    (y z : Vec d) (i j : Fin d) {s : ℝ} (hs : s < 1) :
    (sourceTest φ y j hs).partialDeriv i z =
      -(basisVec i j) * φ (z + s • (y - z)) +
        (1 - s) * (y j - z j) * φ.partialDeriv i (z + s • (y - z)) := by
  let γ := fun z : Vec d => z + s • (y - z)
  have hγ : HasFDerivAt γ ((1 - s) • ContinuousLinearMap.id ℝ (Vec d)) z := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) z).add
      (((hasFDerivAt_const (c := y) z).sub (hasFDerivAt_id (𝕜 := ℝ) z)).const_smul s)
    have he : ContinuousLinearMap.id ℝ (Vec d) + s • (0 - ContinuousLinearMap.id ℝ (Vec d)) =
        (1 - s) • ContinuousLinearMap.id ℝ (Vec d) := by
      apply ContinuousLinearMap.ext
      intro w
      funext k
      simp only [add_apply, sub_apply, zero_apply, ContinuousLinearMap.id_apply,
        smul_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      ring
    rwa [he] at h
  have H := ((hasFDerivAt_const (c := y j) z).sub (hasFDerivAt_apply (𝕜 := ℝ) j z)).mul
    ((φ.contDiff.differentiable (by simp) (γ z)).hasFDerivAt.comp z hγ)
  change fderiv ℝ (fun z => (y j - z j) * φ.toFun (γ z)) z (basisVec i) = _
  have hE : fderiv ℝ (fun z => (y j - z j) * φ.toFun (γ z)) z = _ := H.fderiv
  rw [hE]
  simp only [add_apply, sub_apply, zero_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul]
  have hz : (((fun _ : Vec d => y j) - fun x : Vec d => x j) z) = y j - z j := rfl
  have hcomp : (φ.toFun ∘ γ) z = φ (γ z) := rfl
  simp only [hz, hcomp, zero_sub]
  change (y j - z j) * ((1 - s) * φ.partialDeriv i (γ z)) + φ (γ z) * -basisVec i j = _
  dsimp only [γ]
  ring

/-- Testing with the centre-source coordinate times the affine pullback
cancels the interior time average whenever the source is solenoidal. -/
theorem integral_solenoidal_ioc_source_term {d : ℕ} {J : Vec d → Vec d}
    (hJ : DeRham.is_solenoidal J) (φ : WeakTestFunction (univ : Set (Vec d)))
    (y : Vec d) (j : Fin d) {s : ℝ} (hs : s < 1)
    (hI : Integrable (fun z => ∑ i, J z i * ((1 - s) * (y j - z j) *
      φ.partialDeriv i (z + s • (y - z)))))
    (hφ : Integrable (fun z => J z j * φ (z + s • (y - z)))) :
    (∫ z, ∑ i, J z i * ((1 - s) * (y j - z j) * φ.partialDeriv i (z + s • (y - z)))) =
      ∫ z, J z j * φ (z + s • (y - z)) := by
  have H := hJ (sourceTest φ y j hs)
  simp_rw [sourceTest_partialDeriv φ y _ _ j hs, mul_add, Finset.sum_add_distrib] at H
  have he (z : Vec d) :
      (∑ i, J z i * (-basisVec i j * φ (z + s • (y - z)))) = -(J z j * φ (z + s • (y - z))) := by
    rw [Finset.sum_eq_single j]
    · simp [basisVec_apply]
    · intro i _ hij
      simp [basisVec_apply, Ne.symm hij]
    · simp
  simp_rw [he] at H
  have hn : Integrable (fun z => -(J z j * φ (z + s • (y - z)))) := hφ.neg
  rw [integral_add hn hI] at H
  simp only [integral_neg] at H
  linarith

end IsotropicDrift.Foundations.Bogovskii
