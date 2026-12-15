/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Affine
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.PDE.DGNM.ScalingMeasure
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Translation and dilation of supported Sobolev approximations

The usual transport of a first-order Sobolev representative preserves
the boundary condition given by supported smooth approximation. The
amplitude (R) cancels the derivative factor (R^{-1}).
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff ENNReal Pointwise Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Exact (L^p) scaling of a scalar under an inverse affine map. -/
theorem eLpNorm_comp_invAffine {d : ℕ} (c : Vec d) {R : ℝ} (hR : 0 < R)
    (U : Set (Vec d)) (p : ℝ≥0∞) (g : Vec d → ℝ)
    (hg : AEStronglyMeasurable g (volumeOn U)) :
    eLpNorm (fun x => g (R⁻¹ • (x - c))) p (volumeOn (translateSet c (R • U))) =
      ENNReal.ofReal (R ^ d) ^ (1 / p).toReal * eLpNorm g p (volumeOn U) := by
  let hμ := measurePreserving_inv_smul_restrict_smul_set hR U
  have hm := (hg.smul_measure (ENNReal.ofReal (R ^ d))).comp_measurePreserving hμ
  calc
    _ = eLpNorm (fun x : Vec d => g (R⁻¹ • x)) p (volumeOn (R • U)) :=
      eLpNorm_comp_measurePreserving hm (measurePreserving_subRight_restrict_translateSet c (R • U))
    _ = _ := eLpNormOn_comp_inv_smul_smul_set hR U p g hg

private theorem fderiv_invAffine_amplitude_apply {d : ℕ} {f : Vec d → ℝ} {R : ℝ}
    (hR : 0 < R) (hf : Differentiable ℝ f) (c x : Vec d) (i : Fin d) :
    fderiv ℝ (fun y : Vec d => R * f (R⁻¹ • (y - c))) x (basisVec i) =
      fderiv ℝ f (R⁻¹ • (x - c)) (basisVec i) := by
  have h : HasFDerivAt (fun y : Vec d => R⁻¹ • (y - c))
      (R⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) x :=
    (((ContinuousLinearMap.id ℝ (Vec d)).hasFDerivAt (x := x)).sub_const c).const_smul R⁻¹
  have hD := ((hf _).hasFDerivAt.comp x h).const_smul R
  change HasFDerivAt (fun y : Vec d => R * f (R⁻¹ • (y - c))) _ x at hD
  rw [hD.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]

/-- Transport supported smooth approximants to a translated positive
dilation of the domain. -/
noncomputable def affineSupportedSmoothApproximation {d : ℕ}
    {U : Set (Vec d)} {p : ℝ≥0∞} {u : W1pFunction U p}
    (h : u.SupportedSmoothApproximation) (c : Vec d) {R : ℝ} (hR : 0 < R) :
    ((u.dilate hR).translate c).SupportedSmoothApproximation := by
  let V := translateSet c (R • U)
  let E := DGNM.affineScale c hR.ne'
  let ψ (n : ℕ) (x : Vec d) := R * h.approx n (E.symm x)
  have hψ (n : ℕ) (x : Vec d) : ψ n x = R * h.approx n (R⁻¹ • (x - c)) := rfl
  have htrans (f : Vec d → ℝ) (hf : AEStronglyMeasurable f (volumeOn U)) :=
    eLpNorm_comp_invAffine c hR U p f hf
  let A := ENNReal.ofReal (R ^ d) ^ (1 / p).toReal
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hA' : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => R⁻¹ • (x - c)) :=
      (contDiff_id.sub contDiff_const).const_smul R⁻¹
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => R * h.approx n (R⁻¹ • (x - c)))
    simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul] using
      ((h.approx_smooth n).comp hA').const_smul R
  · intro n
    exact ((h.approx_hasCompactSupport n).comp_homeomorph E.symm).mul_left
  · intro n x hx
    have hsub : tsupport (ψ n) ⊆ tsupport (h.approx n ∘ E.symm) :=
      tsupport_mul_subset_right
    have hx' := hsub hx
    rw [tsupport_comp_eq_preimage] at hx'
    have hxU := h.approx_tsupport_subset n hx'
    refine mem_translateSet_iff_sub_mem.mpr ⟨E.symm x, hxU, ?_⟩
    change R • (R⁻¹ • (x - c)) = x - c
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  · have hEq (n : ℕ) :
        eLpNorm (ψ n - ((u.dilate hR).translate c).toFun) p (volumeOn V) =
          (‖R‖ₑ * A) * eLpNorm (h.approx n - u.toFun) p (volumeOn U) := by
      have hf : AEStronglyMeasurable (h.approx n - u.toFun) (volumeOn U) :=
        (h.approx_smooth n).continuous.aestronglyMeasurable.sub u.memLp.aestronglyMeasurable
      have he : ψ n - ((u.dilate hR).translate c).toFun =
          R • fun x => (h.approx n - u.toFun) (R⁻¹ • (x - c)) := by
        funext x
        simp only [Pi.sub_apply, hψ, W1pFunction.translate_toFun, W1pFunction.dilate_toFun,
          Pi.smul_apply, smul_eq_mul, mul_sub]
      rw [he, eLpNorm_const_smul, htrans _ hf, ← mul_assoc]
    have ht := ENNReal.Tendsto.const_mul (a := ‖R‖ₑ * A) h.tendsto_value
      (Or.inr (ENNReal.mul_ne_top (by simp) hA))
    simpa only [mul_zero] using ht.congr (fun n => (hEq n).symm)
  · intro i
    have hEq (n : ℕ) :
        eLpNorm (fun x => (fderiv ℝ (ψ n) x) (basisVec i) -
          ((u.dilate hR).translate c).grad x i) p (volumeOn V) =
          A * eLpNorm (fun x => (fderiv ℝ (h.approx n) x) (basisVec i) - u.grad x i)
            p (volumeOn U) := by
      have hf : Continuous (fun x => (fderiv ℝ (h.approx n) x) (basisVec i)) :=
        ((h.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
      have he (x : Vec d) : (fderiv ℝ (ψ n) x) (basisVec i) =
          (fderiv ℝ (h.approx n) (R⁻¹ • (x - c))) (basisVec i) :=
        fderiv_invAffine_amplitude_apply hR ((h.approx_smooth n).differentiable (by simp)) c x i
      simp_rw [he, W1pFunction.translate_grad, W1pFunction.dilate_grad]
      exact htrans _ (hf.aestronglyMeasurable.sub (u.gradMemLp i).aestronglyMeasurable)
    have ht := ENNReal.Tendsto.const_mul (a := A) (h.tendsto_grad i) (Or.inr hA)
    simpa only [mul_zero] using ht.congr (fun n => (hEq n).symm)

/-- A dilation followed by translation preserves the zero trace of an
(H^1_0) representative. -/
@[expose] noncomputable def affineH10 {d : ℕ} {U : Set (Vec d)} (w : H10Function U)
    (c : Vec d) {R : ℝ} (hR : 0 < R) : H10Function (translateSet c (R • U)) :=
  ((w.toH1Function.dilate hR).translate c).toH10Function
    (affineSupportedSmoothApproximation w.supportedSmoothApproximation c hR)

/-- The gradient of an affinely transported lift retains its amplitude. -/
@[simp]
theorem affineH10_grad {d : ℕ} {U : Set (Vec d)} (w : H10Function U)
    (c : Vec d) {R : ℝ} (hR : 0 < R) (x : Vec d) :
    (affineH10 w c hR).grad x = w.grad (R⁻¹ • (x - c)) := rfl

/-- The value of an affinely transported lift gains one power of length. -/
@[simp]
theorem affineH10_apply {d : ℕ} {U : Set (Vec d)} (w : H10Function U)
    (c : Vec d) {R : ℝ} (hR : 0 < R) (x : Vec d) :
    affineH10 w c hR x = R * w (R⁻¹ • (x - c)) := rfl

end IsotropicDrift.Foundations.Bogovskii
