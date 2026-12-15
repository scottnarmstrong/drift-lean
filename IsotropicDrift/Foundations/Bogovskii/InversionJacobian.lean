/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SphereInversion
import Mathlib.LinearAlgebra.Determinant

/-!
# The Jacobian of spherical inversion

The absolute determinant supplies the change of variables
in the boundary reflection of the ball Neumann problem.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem matVecMul_radialReflectionMatrix_add {d : ℕ} (x u v : Vec d) :
    matVecMul (radialReflectionMatrix x) (u + v) =
      matVecMul (radialReflectionMatrix x) u + matVecMul (radialReflectionMatrix x) v :=
  Matrix.mulVec_add _ _ _

/-- The native radial reflection preserves Euclidean pairings. -/
theorem vecDot_radialReflectionMatrix {d : ℕ} (x u v : Vec d) :
    vecDot (matVecMul (radialReflectionMatrix x) u)
      (matVecMul (radialReflectionMatrix x) v) = vecDot u v := by
  have h := vecNormSq_matVecMul_radialReflectionMatrix x (u + v)
  rw [matVecMul_radialReflectionMatrix_add, vecNormSq_add_expand,
    vecNormSq_matVecMul_radialReflectionMatrix, vecNormSq_matVecMul_radialReflectionMatrix,
    vecNormSq_add_expand] at h
  linarith

private theorem mulVec_basisVec {d : ℕ} (A : Mat d) (i j : Fin d) :
    A.mulVec (basisVec j) i = A i j := by
  classical
  simp [Matrix.mulVec, dotProduct, basisVec_apply]

private theorem abs_det_radialReflectionMatrix {d : ℕ} (x : Vec d) :
    |(radialReflectionMatrix x).det| = 1 := by
  classical
  let A := radialReflectionMatrix x
  have hA : A.transpose * A = 1 := by
    ext i j
    have h := vecDot_radialReflectionMatrix x (basisVec i) (basisVec j)
    change vecDot (A.mulVec (basisVec i)) (A.mulVec (basisVec j)) = _ at h
    rw [vecDot_basisVec_left] at h
    simp only [vecDot, mulVec_basisVec] at h
    rw [Matrix.mul_apply]
    simpa only [Matrix.transpose_apply, Matrix.one_apply, basisVec_apply, eq_comm] using h
  have he := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at he
  have hsq : |A.det| ^ 2 = 1 := by rw [sq_abs, pow_two, he]
  have hn := abs_nonneg A.det
  nlinarith [sq_nonneg (|A.det| - 1)]

/-- The absolute inversion Jacobian is the inverse squared radius to
the power of the dimension. -/
theorem abs_det_fderiv_sphereInversion {d : ℕ} {x : Vec d} (hx : x ≠ 0) :
    |(fderiv ℝ sphereInversion x).det| = ((vecNormSq x)⁻¹) ^ d := by
  classical
  let L := (fderiv ℝ sphereInversion x).toLinearMap
  let b := Pi.basisFun ℝ (Fin d)
  have hb (j : Fin d) : b j = basisVec j := by
    ext i
    simp [b, Pi.basisFun_apply, basisVec_apply, Pi.single_apply]
  have hm : L.toMatrix b b = (-(vecNormSq x)⁻¹) • radialReflectionMatrix x := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb]
    change (fderiv ℝ sphereInversion x (basisVec j)) i =
      (-(vecNormSq x)⁻¹) * radialReflectionMatrix x i j
    exact fderiv_sphereInversion_apply_basisVec hx j i
  change |LinearMap.det L| = _
  rw [← LinearMap.det_toMatrix b, hm, Matrix.det_smul, Fintype.card_fin,
    abs_mul, abs_pow, abs_neg, abs_of_nonneg (inv_nonneg.mpr (vecNormSq_nonneg x)),
    abs_det_radialReflectionMatrix, mul_one]

/-- Change of variables through spherical inversion on a measurable
subset of the punctured space. -/
theorem integral_image_sphereInversion {d : ℕ} {U : Set (Vec d)} (hU : MeasurableSet U)
    (hU₀ : 0 ∉ U) (f : Vec d → ℝ) :
    (∫ x in Set.image sphereInversion U, f x) =
      ∫ x in U, ((vecNormSq x)⁻¹) ^ d * f (sphereInversion x) := by
  have hn (x : Vec d) (hx : x ∈ U) : x ≠ 0 := fun he => hU₀ (he ▸ hx)
  have hD (x : Vec d) (hx : x ∈ U) :
      HasFDerivWithinAt sphereInversion (fderiv ℝ sphereInversion x) U x :=
    ((contDiffOn_sphereInversion.contDiffAt
      (isOpen_compl_singleton.mem_nhds (hn x hx))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU hD
    sphereInversion_involutive.injective.injOn f]
  apply setIntegral_congr_fun hU
  intro x hx
  change |(fderiv ℝ sphereInversion x).det| * f (sphereInversion x) = _
  rw [abs_det_fderiv_sphereInversion (hn x hx)]

end IsotropicDrift.Foundations.Bogovskii
