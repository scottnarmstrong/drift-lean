/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.InversionJacobian
public import PDEFoundation.Sobolev.ClassicalGradient

/-!
# Pullback of gradients under inversion

The Jacobian is symmetric. The reflected Sobolev
gradient can therefore be expressed with the same radial matrix.
-/

public section

open Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The symmetric differential of inversion acts on a gradient by a
negative radial reflection scaled by the inverse squared radius. -/
@[expose] noncomputable def inversionGradient {d : ℕ} (F : Vec d → Vec d) (x : Vec d) : Vec d :=
  (-(vecNormSq x)⁻¹) • matVecMul (radialReflectionMatrix x) (F (sphereInversion x))

/-- Spherical inversion gives this pointwise chain rule off the origin. -/
theorem classicalGradient_comp_sphereInversion {d : ℕ} {u : Vec d → ℝ}
    {x : Vec d} (hx : x ≠ 0) (hu : DifferentiableAt ℝ u (sphereInversion x)) :
    classicalGradient (u ∘ sphereInversion) x = inversionGradient (classicalGradient u) x := by
  have hdiff : DifferentiableAt ℝ (sphereInversion (d := d)) x :=
    (contDiffOn_sphereInversion.contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  ext i
  rw [classicalGradient_apply, fderiv_comp x hu hdiff, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_vecDot_classicalGradient]
  have hsym (j : Fin d) : radialReflectionMatrix x j i = radialReflectionMatrix x i j := by
    simp only [radialReflectionMatrix, Matrix.sub_apply, Matrix.smul_apply,
      radialProjectionMatrix_apply, Matrix.one_apply, eq_comm, mul_comm]
  simp_rw [vecDot, fderiv_sphereInversion_apply_basisVec hx, hsym]
  simp only [inversionGradient, Pi.smul_apply, smul_eq_mul, matVecMul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The Euclidean gradient size is multiplied by the inverse squared
radius. -/
theorem vecEuclideanNorm_inversionGradient {d : ℕ} (F : Vec d → Vec d) (x : Vec d) :
    vecEuclideanNorm (inversionGradient F x) =
      (vecNormSq x)⁻¹ * vecEuclideanNorm (F (sphereInversion x)) := by
  rw [inversionGradient, vecEuclideanNorm_smul, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (vecNormSq_nonneg _)),
    vecEuclideanNorm_matVecMul_radialReflectionMatrix]

/-- Reflection of a gradient difference agrees with the difference
of the reflected gradients. -/
theorem inversionGradient_sub {d : ℕ} (F G : Vec d → Vec d) :
    inversionGradient (F - G) = inversionGradient F - inversionGradient G := by
  funext x
  simp only [inversionGradient, Pi.sub_apply]
  rw [← smul_sub]
  congr 1
  exact Matrix.mulVec_sub _ _ _

/-- The radial reflection matrix is unchanged by the inversion. -/
theorem radialReflectionMatrix_sphereInversion {d : ℕ} {x : Vec d} (hx : x ≠ 0) :
    radialReflectionMatrix (sphereInversion x) = radialReflectionMatrix x := by
  have hq : vecNormSq x ≠ 0 := vecNormSq_eq_zero_iff.not.mpr hx
  ext i j
  simp only [radialReflectionMatrix, Matrix.sub_apply, Matrix.smul_apply, radialProjectionMatrix_apply,
    vecNormSq_sphereInversion]
  have he (k : Fin d) : sphereInversion x k = (vecNormSq x)⁻¹ * x k := rfl
  rw [he i, he j]
  congr 2
  field_simp

end IsotropicDrift.Foundations.Bogovskii
