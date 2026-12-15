/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.Affine

/-! # Similarities preserve zero trace

Transport the supported smooth approximants of a representative-level
H¹₀ function and apply the exact norm scaling to the approximation errors.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE MeasureTheory Filter
open scoped ENNReal Topology

variable {d : ℕ}

/-- The amplitude cancels the inverse dilation in the Fréchet derivative. -/
theorem fderiv_affine_approx {f : Vec d → ℝ}
    (hf : Differentiable ℝ f) (c : Vec d) {r : ℝ} (hr : 0 < r) (x : Vec d) :
    fderiv ℝ (fun y => r * f (r⁻¹ • (y - c))) x =
      fderiv ℝ f (r⁻¹ • (x - c)) := by
  let g := fun y : Vec d => f (r⁻¹ • y)
  have hsmul : Differentiable ℝ (fun y : Vec d => r⁻¹ • y) := by fun_prop
  have hg : Differentiable ℝ g := hf.comp hsmul
  calc
    _ = fderiv ℝ (fun y : Vec d => r • g (y + -c)) x := by simp only [g, sub_eq_add_neg, smul_eq_mul]
    _ = r • fderiv ℝ g (x + -c) := by
      rw [fderiv_fun_const_smul ((differentiableAt_comp_add_right (-c)).mpr (hg (x + -c))),
        fderiv_comp_add_right]
    _ = _ := by
      rw [show g = (fun y => f (r⁻¹ • y)) by rfl, fderiv_comp_smul, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul, ← sub_eq_add_neg]

/-- Affine image transport on H¹₀, preserving the amplitude convention of
`affineH1` and the support and convergence of the defining approximants. -/
noncomputable def affineH10 {U : Set (Vec d)} (u : H10Function U)
    (c : Vec d) {r : ℝ} (hr : 0 < r) : H10Function (affineDomain c r U) := by
  let e := (Homeomorph.subRight c).trans
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne') : Vec d ≃ₜ Vec d)
  let a := fun n x => r * u.approx n (e x)
  have he (x : Vec d) : e x = r⁻¹ • (x - c) := rfl
  have ha (n : ℕ) : a n = (fun y => r * u.approx n y) ∘ e := rfl
  let J := ENNReal.ofReal (r ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hJ : J ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hRtop : ‖r‖ₑ ≠ ∞ := by finiteness
  refine
    { toH1Function := affineH1 u.toH1Function c hr
      approx := a
      approx_smooth := fun n => ?_
      approx_hasCompactSupport := fun n => ?_
      approx_support_subset := fun n => ?_
      tendsto_approx := ?_
      tendsto_approx_grad := fun i => ?_ }
  · exact contDiff_const.mul ((u.approx_smooth n).comp
      ((contDiff_id.sub contDiff_const).const_smul r⁻¹))
  · rw [ha]
    have hc : HasCompactSupport (fun y => r * u.approx n y) :=
      HasCompactSupport.mul_left (f := fun _ => r) (u.approx_hasCompactSupport n)
    exact hc.comp_homeomorph e
  · intro x hx
    rw [ha, tsupport_comp_eq_preimage] at hx
    apply (mem_affineDomain_iff hr.ne').mpr
    apply u.approx_support_subset n
    apply closure_mono _ hx
    intro y hy hzero
    exact hy (by simp only [hzero, mul_zero])
  · have hnorm (n : ℕ) :
        eLpNorm (fun x => a n x - (affineH1 u.toH1Function c hr).toFun x) 2
          (volumeOn (affineDomain c r U)) =
          ‖r‖ₑ * J * eLpNorm (fun x => u.approx n x - u.toH1Function.toFun x) 2
            (volumeOn U) := by
      have hmeas : AEStronglyMeasurable (fun x => u.approx n x - u.toH1Function.toFun x)
          (volumeOn U) :=
        (u.approx_smooth n).continuous.aestronglyMeasurable.sub
          u.toH1Function.memL2.aestronglyMeasurable
      have hf : (fun x => a n x - (affineH1 u.toH1Function c hr).toFun x) =
          r • (fun x => u.approx n (r⁻¹ • (x - c)) -
            u.toH1Function.toFun (r⁻¹ • (x - c))) := by
        funext x
        simp only [a, he, affineH1_toFun, Pi.smul_apply, smul_eq_mul, mul_sub]
      rw [hf, eLpNorm_const_smul]
      have hn := eLpNormOn_comp_affineInv c hr 2 hmeas
      change eLpNorm _ 2 _ = J * eLpNorm _ 2 _ at hn
      rw [hn, mul_assoc]
    simp_rw [hnorm]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul u.tendsto_approx
      (Or.inr (ENNReal.mul_ne_top hRtop hJ))
  · have hnorm (n : ℕ) :
        eLpNorm (fun x => fderiv ℝ (a n) x (basisVec i) -
          (affineH1 u.toH1Function c hr).grad x i) 2 (volumeOn (affineDomain c r U)) =
          J * eLpNorm (fun x => fderiv ℝ (u.approx n) x (basisVec i) -
            u.toH1Function.grad x i) 2 (volumeOn U) := by
      have hmeas : AEStronglyMeasurable
          (fun x => fderiv ℝ (u.approx n) x (basisVec i) - u.toH1Function.grad x i)
          (volumeOn U) :=
        (((u.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
          ).aestronglyMeasurable.sub (u.toH1Function.gradMemL2 i).aestronglyMeasurable
      simp only [a, he, fderiv_affine_approx ((u.approx_smooth n).differentiable (by simp))
        c hr, affineH1_grad]
      exact eLpNormOn_comp_affineInv c hr 2 hmeas
    simp_rw [hnorm]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (u.tendsto_approx_grad i) (Or.inr hJ)

end IsotropicDrift.Foundations.Scaling
