/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayInterpolation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Cancellation in the differentiated supported kernel

Differentiate the source-point integrand in (e.homotopy) before
integrating ray time. Separating differentiation in displacement from
differentiation of the base point isolates a mean-zero compact bump.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Differentiating the (i)th displacement component times the averaging
density in direction (k) gives this compactly supported profile. -/
noncomputable def displacementDerivativeProfile {d : ℕ} (θ : Vec d → ℝ) (x y : Vec d)
    (i k : Fin d) : ℝ :=
  (if i = k then 1 else 0) * θ y + (y i - x i) * fderiv ℝ θ y (basisVec k)

private theorem fderiv_centered_coordinate {d : ℕ} (x y : Vec d) (i : Fin d) :
    HasFDerivAt (fun w => w i - x i) (ContinuousLinearMap.proj (R := ℝ) i) y := by
  let L : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have h := L.hasFDerivAt (x := y) |>.sub (hasFDerivAt_const (x := y) (c := x i))
  rw [sub_zero] at h
  exact h

/-- The profile is exactly the derivative of a centered coordinate times the
density. This identifies the cancellation independently of the current. -/
theorem displacementDerivativeProfile_eq_fderiv {d : ℕ} {θ : Vec d → ℝ}
    (hθ : Differentiable ℝ θ) (x y : Vec d) (i k : Fin d) :
    displacementDerivativeProfile θ x y i k =
      fderiv ℝ (fun w => (w i - x i) * θ w) y (basisVec k) := by
  have h := ((fderiv_centered_coordinate x y i).mul (hθ y).hasFDerivAt).fderiv
  change fderiv ℝ (fun w => (w i - x i) * θ w) y = _ at h
  rw [h]
  simp only [displacementDerivativeProfile, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, basisVec_apply]
  ring

/-- A coordinate derivative of a compactly supported C¹ function has zero integral. -/
theorem integral_fderiv_basisVec_eq_zero {d : ℕ} {F : Vec d → ℝ}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) (k : Fin d) :
    (∫ y, fderiv ℝ F y (basisVec k)) = 0 := by
  have hD : Integrable (fun y => fderiv ℝ F y (basisVec k)) :=
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hFc.fderiv_apply ℝ (basisVec k))
  have h0 : Integrable (fun _ : Vec d => (0 : ℝ)) := integrable_zero _ _ _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Vec d => (1 : ℝ)) (g := F) (v := basisVec k)
    (by simpa only [fderiv_const_apply, zero_apply, zero_mul] using h0)
    (by simpa only [one_mul] using hD)
    (by simpa only [one_mul] using hF.continuous.integrable_of_hasCompactSupport hFc)
    (fun _ _ => differentiableAt_const _)
    (fun y _ => hF.differentiable one_ne_zero y)
  simpa only [one_mul, fderiv_const_apply, zero_apply, zero_mul,
    integral_zero, neg_zero] using h

/-- The displacement derivative has zero spatial mean for each observation
point and each derivative direction. -/
theorem integral_displacementDerivativeProfile_eq_zero {d : ℕ} {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) (x : Vec d) (i k : Fin d) :
    (∫ y, displacementDerivativeProfile θ x y i k) = 0 := by
  let F : Vec d → ℝ := fun y => (y i - x i) * θ y
  have hF : ContDiff ℝ 1 F := by
    dsimp only [F]
    fun_prop
  simpa only [F, displacementDerivativeProfile_eq_fderiv (hθ.differentiable one_ne_zero)] using
    integral_fderiv_basisVec_eq_zero hF hθc.mul_left k

/-- At every positive ray scale, the displacement derivative also has
zero spatial mean in the source variable. -/
theorem integral_displacementDerivativeProfile_source_eq_zero {d : ℕ} {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) (x : Vec d) {v : ℝ} (hv : 0 < v)
    (i k : Fin d) :
    (∫ z, displacementDerivativeProfile θ x (x + v • (x - z)) i k) = 0 := by
  let F : Vec d → ℝ := fun y => displacementDerivativeProfile θ x y i k
  calc
    _ = ∫ z, F (dilationRay x z v) := by
      simpa only [dilationRay] using (integral_sub_left_eq_self
        (fun w : Vec d => F (x + v • w)) volume x).trans
        (integral_sub_right_eq_self (fun w : Vec d => F (x + v • w)) x).symm
    _ = (v ^ d)⁻¹ * ∫ y, F y := integral_comp_dilationRay F x hv
    _ = 0 := by rw [integral_displacementDerivativeProfile_eq_zero hθ hθc x i k, mul_zero]

/-- The derivative of the source-point ray integrand is the sum of the
mean-zero displacement profile and the lower-order base-point derivative. -/
theorem fderiv_ray_integrand_eq {d : ℕ} {θ : Vec d → ℝ} (hθ : Differentiable ℝ θ)
    (x z : Vec d) (v : ℝ) (i k : Fin d) :
    fderiv ℝ (fun w => v * (1 + v) ^ (d - 2) * θ (w + v • (w - z)) * (w i - z i))
      x (basisVec k) =
      v * (1 + v) ^ (d - 2) *
        (displacementDerivativeProfile θ x (x + v • (x - z)) i k +
          (x i - z i) * fderiv ℝ θ (x + v • (x - z)) (basisVec k)) := by
  let L := ContinuousLinearMap.id ℝ (Vec d)
  have hsub : HasFDerivAt (fun w => w - z) L x := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (x := x) (c := z))
    rw [sub_zero] at h
    exact h
  have ha : HasFDerivAt (fun w => w + v • (w - z)) (L + v • L) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).add (hsub.const_smul v)
  have hb := (hθ _).hasFDerivAt.comp x ha
  have h := ((hb.const_mul (v * (1 + v) ^ (d - 2))).mul
    (fderiv_centered_coordinate z x i)).fderiv
  change fderiv ℝ (fun w => v * (1 + v) ^ (d - 2) * θ (w + v • (w - z)) * (w i - z i)) x = _ at h
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, L,
    ContinuousLinearMap.id_apply, map_add, map_smul, ContinuousLinearMap.proj_apply,
    basisVec_apply, Function.comp_apply, displacementDerivativeProfile, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply]
  ring

end IsotropicDrift.Foundations.DeRham
