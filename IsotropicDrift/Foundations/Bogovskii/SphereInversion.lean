/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.PlanarRadialProjection
public import PDEFoundation.Analysis.RadialQuadraticDerivative
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Spherical inversion on the native vector carrier

Inversion fixes the unit sphere and exchanges the inner
and outer collars. Its derivative is a scaled orthogonal reflection.
-/

public section

open Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE MeasureTheory

/-- Inversion in the unit sphere, extended at the origin by zero. -/
@[expose] noncomputable def sphereInversion {d : ℕ} (x : Vec d) : Vec d :=
  (vecNormSq x)⁻¹ • x

/-- Inversion takes the reciprocal of the squared radius. -/
theorem vecNormSq_sphereInversion {d : ℕ} (x : Vec d) :
    vecNormSq (sphereInversion x) = (vecNormSq x)⁻¹ := by
  rw [sphereInversion, vecNormSq_smul]
  by_cases h : vecNormSq x = 0
  · simp [h]
  · field_simp

/-- Inversion is an involution on the ambient space. -/
theorem sphereInversion_involutive {d : ℕ} : Function.Involutive (sphereInversion (d := d)) := by
  intro x
  have he : sphereInversion (sphereInversion x) = vecNormSq x • ((vecNormSq x)⁻¹ • x) := by
    unfold sphereInversion at ⊢
    change (vecNormSq (sphereInversion x))⁻¹ • sphereInversion x = _
    rw [vecNormSq_sphereInversion, inv_inv]
    rfl
  rw [he]
  by_cases hx : x = 0
  · simp [hx]
  · rw [smul_smul, mul_inv_cancel₀ (vecNormSq_eq_zero_iff.not.mpr hx), one_smul]

/-- On the unit sphere the inversion is the identity. -/
theorem sphereInversion_eq_self_of_vecNormSq_eq_one {d : ℕ} {x : Vec d}
    (hx : vecNormSq x = 1) : sphereInversion x = x := by
  simp [sphereInversion, hx]

/-- The inversion is smooth off the origin. -/
theorem contDiffOn_sphereInversion {d : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞) (sphereInversion (d := d)) ({0}ᶜ : Set (Vec d)) := by
  have hq : ContDiff ℝ (⊤ : ℕ∞) (vecNormSq (d := d)) := by
    unfold vecNormSq vecDot
    fun_prop
  exact (hq.contDiffOn.inv (fun _ hx => vecNormSq_eq_zero_iff.not.mpr hx)).smul contDiffOn_id

/-- On the punctured space the coordinate differential is radial
reflection followed by multiplication by the inverse squared radius.
The minus sign accounts for the convention of radial reflection in EllipticRegularityLean. -/
theorem fderiv_sphereInversion_apply_basisVec {d : ℕ} {x : Vec d} (hx : x ≠ 0)
    (i j : Fin d) :
    (fderiv ℝ sphereInversion x (basisVec i)) j =
      -(vecNormSq x)⁻¹ * radialReflectionMatrix x j i := by
  have hq : vecNormSq x ≠ 0 := vecNormSq_eq_zero_iff.not.mpr hx
  let a := fun y : Vec d => (vecNormSq y) ^ (-1 : ℝ)
  have ha (y : Vec d) : a y = (vecNormSq y)⁻¹ := by
    simp only [a, Real.rpow_neg_one]
  have hqa : DifferentiableAt ℝ a x := by
    have hs : Differentiable ℝ (vecNormSq (d := d)) := by
      unfold vecNormSq vecDot
      fun_prop
    exact hs.differentiableAt.rpow_const (Or.inl hq)
  have hcoord := (hqa.hasFDerivAt.mul (hasFDerivAt_apply (𝕜 := ℝ) j x)).fderiv
  change fderiv ℝ (fun y => a y * y j) x = _ at hcoord
  have hD : DifferentiableAt ℝ (sphereInversion (d := d)) x :=
    ((contDiffOn_sphereInversion (d := d)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have hcomp := ((hasFDerivAt_apply (𝕜 := ℝ) j (sphereInversion x)).comp x
    hD.hasFDerivAt).fderiv
  have hf : (fun y : Vec d => sphereInversion y j) = fun y => a y * y j := by
    funext y
    simp only [sphereInversion, Pi.smul_apply, smul_eq_mul, ha y]
  change fderiv ℝ (fun y : Vec d => sphereInversion y j) x =
    (ContinuousLinearMap.proj j).comp (fderiv ℝ sphereInversion x) at hcomp
  have hgrad : fderiv ℝ a x (basisVec i) =
      (-1 : ℝ) * (vecNormSq x) ^ ((-1 : ℝ) - 1) * (2 * x i) := by
    simpa only [a, classicalGradient_apply] using
      congrFun (classicalGradient_vecNormSq_rpow (-1) x hx) i
  rw [← show ((ContinuousLinearMap.proj j).comp (fderiv ℝ sphereInversion x)) (basisVec i)
    = (fderiv ℝ sphereInversion x (basisVec i)) j from rfl, ← hcomp, hf, hcoord]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, ha x, hgrad, radialReflectionMatrix,
    Matrix.sub_apply, Matrix.smul_apply, radialProjectionMatrix_apply, Matrix.one_apply, basisVec_apply]
  rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num,
    Real.rpow_neg (vecNormSq_nonneg x), Real.rpow_two]
  by_cases hij : i = j <;> simp [eq_comm, hij] <;> (field_simp <;> ring)

end IsotropicDrift.Foundations.Bogovskii
