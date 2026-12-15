/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.AnnulusGeometry
public import PDEFoundation.Analysis.Newtonian.Representation.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Inversion across a spherical wall

For the round-shell projection in Section 4 of an earlier version, sphere inversion exchanges inner and outer collars. Its derivative
is a positive scalar times a Euclidean orthogonal reflection.
-/

@[expose] public section

open PDE Set

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

noncomputable section

/-- Inversion in the sphere of radius r centered at the origin. -/
def sphereInversion (r : ℝ) (x : Vec d) : Vec d :=
  (r ^ 2 / vecNormSq x) • x

private theorem vecNormSq_pos {x : Vec d} (hx : x ≠ 0) : 0 < vecNormSq x :=
  lt_of_le_of_ne (vecNormSq_nonneg x) (Ne.symm fun h => hx (vecNormSq_eq_zero_iff.mp h))

/-- Inversion fixes every point of its reflecting sphere. -/
theorem sphereInversion_eq_self_of_sq (r : ℝ) (hr : r ≠ 0) {x : Vec d}
    (hx : vecNormSq x = r ^ 2) : sphereInversion r x = x := by
  rw [sphereInversion, hx, div_self (pow_ne_zero _ hr), one_smul]

/-- The inverted radius is the square of the wall radius divided by the
original distance to the origin. -/
theorem vecEuclideanNorm_sphereInversion (r : ℝ) {x : Vec d} (hx : x ≠ 0) :
    vecEuclideanNorm (sphereInversion r x) = r ^ 2 / vecEuclideanNorm x := by
  have hn : 0 < vecEuclideanNorm x := lt_of_le_of_ne (vecEuclideanNorm_nonneg x)
    (Ne.symm fun h => hx (vecEuclideanNorm_eq_zero_iff.mp h))
  rw [sphereInversion, vecEuclideanNorm_smul, abs_of_nonneg (div_nonneg (sq_nonneg r) (vecNormSq_nonneg x)),
    ← vecEuclideanNorm_sq]
  field_simp

/-- Sphere inversion is an involution. -/
theorem sphereInversion_sphereInversion (r : ℝ) (hr : r ≠ 0) (x : Vec d) :
    sphereInversion r (sphereInversion r x) = x := by
  by_cases hx : x = 0
  · subst x
    simp only [sphereInversion, smul_zero]
  · have hq := (vecNormSq_pos hx).ne'
    have he : r ^ 2 / ((r ^ 2 / vecNormSq x) ^ 2 * vecNormSq x) * (r ^ 2 / vecNormSq x) = 1 := by
      field_simp
    rw [sphereInversion, sphereInversion, vecNormSq_smul, smul_smul, he, one_smul]

/-- Away from its center, inversion is smooth. -/
theorem contDiffOn_sphereInversion (r : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sphereInversion (d := d) r) ({0}ᶜ : Set (Vec d)) := by
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) (vecNormSq : Vec d → ℝ) ({0}ᶜ : Set (Vec d)) := contDiff_vecNormSq.contDiffOn
  exact (contDiffOn_const.div hq fun _ hx => (vecNormSq_pos hx).ne').smul contDiffOn_id

/-- Native dot product in the second variable written as a continuous
linear functional. -/
def dotCLM (x : Vec d) : Vec d →L[ℝ] ℝ :=
  ∑ i, x i • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)

/-- Evaluation of the dot product functional. -/
theorem dotCLM_apply (x v : Vec d) : dotCLM x v = vecDot x v := by
  simp only [dotCLM, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, vecDot]

/-- Linear reflection in the hyperplane orthogonal to x. -/
def normalReflection (x : Vec d) : Vec d →L[ℝ] Vec d :=
  ContinuousLinearMap.id ℝ (Vec d) - (2 / vecNormSq x) • (dotCLM x).smulRight x

/-- The native reflection formula applied to a vector. -/
theorem normalReflection_apply (x v : Vec d) :
    normalReflection x v = v - (2 * vecDot x v / vecNormSq x) • x := by
  simp only [normalReflection, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, dotCLM_apply, smul_smul]
  rw [div_mul_eq_mul_div]

private theorem dot_sub_right (x v w : Vec d) : vecDot x (v - w) = vecDot x v - vecDot x w := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem dot_smul_right (x v : Vec d) (a : ℝ) : vecDot x (a • v) = a * vecDot x v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dot_reflection (x v : Vec d) (hx : x ≠ 0) :
    vecDot x (normalReflection x v) = -vecDot x v := by
  rw [normalReflection_apply, dot_sub_right, dot_smul_right,
    show vecDot x x = vecNormSq x from rfl, div_mul_cancel₀ _ (vecNormSq_pos hx).ne']
  ring

/-- Reflection applied twice is the identity. -/
theorem normalReflection_normalReflection {x : Vec d} (hx : x ≠ 0) (v : Vec d) :
    normalReflection x (normalReflection x v) = v := by
  rw [normalReflection_apply x (normalReflection x v), dot_reflection x v hx,
    normalReflection_apply x v, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Reflection is self-adjoint for the Euclidean dot product. -/
theorem vecDot_normalReflection (x v w : Vec d) :
    vecDot (normalReflection x v) w = vecDot v (normalReflection x w) := by
  rw [normalReflection_apply, normalReflection_apply, vecDot_comm _ w,
    dot_sub_right, dot_sub_right, dot_smul_right, dot_smul_right,
    vecDot_comm w v, vecDot_comm w x, vecDot_comm v x]
  ring

/-- The reflecting derivative preserves Euclidean dot products before
the scalar conformal factor is applied. -/
theorem vecDot_normalReflection_normalReflection {x : Vec d} (hx : x ≠ 0) (v w : Vec d) :
    vecDot (normalReflection x v) (normalReflection x w) = vecDot v w := by
  rw [vecDot_normalReflection, normalReflection_normalReflection hx]

/-- Fréchet derivative of sphere inversion, in native Euclidean coordinates. -/
theorem hasFDerivAt_sphereInversion (r : ℝ) {x : Vec d} (hx : x ≠ 0) :
    HasFDerivAt (sphereInversion r) ((r ^ 2 / vecNormSq x) • normalReflection x) x := by
  let q := vecNormSq x
  have hq : q ≠ 0 := (vecNormSq_pos hx).ne'
  have hqD : HasFDerivAt (vecNormSq : Vec d → ℝ) ((2 : ℝ) • dotCLM x) x := by
    have he : (2 : ℝ) • dotCLM x = fderiv ℝ vecNormSq x := by
      ext v
      rw [smul_apply, dotCLM_apply, smul_eq_mul, NewtonRepresentation.fderiv_vecNormSq_apply]
    rw [he]
    exact (NewtonRepresentation.hasFDerivAt_vecNormSq x).differentiableAt.hasFDerivAt
  have hD := (hasDerivAt_inv hq).comp_hasFDerivAt x hqD
  have hF := (hD.const_mul (r ^ 2)).smul (hasFDerivAt_id x)
  have hf : (fun y : Vec d => (r ^ 2 * (vecNormSq y)⁻¹) • y) = sphereInversion r := by
    funext y
    rw [sphereInversion, div_eq_mul_inv]
  change HasFDerivAt (fun y : Vec d => (r ^ 2 * (vecNormSq y)⁻¹) • y) _ x at hF
  rw [hf] at hF
  convert hF using 1
  ext v i
  simp only [normalReflection_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    smul_eq_mul, dotCLM_apply, id_eq, Function.comp_apply, q]
  field_simp [(vecNormSq_pos hx).ne']
  ring

private theorem abs_det_normalReflection {x : Vec d} (hx : x ≠ 0) :
    |(normalReflection x).det| = 1 := by
  let L := (normalReflection x).toLinearMap
  have hl : L.comp L = LinearMap.id := by
    ext v i
    exact congrFun (normalReflection_normalReflection hx _) i
  have hd : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp, hl, LinearMap.det_id]
  have ha : |LinearMap.det L| ^ 2 = 1 := by
    rw [sq_abs, pow_two, hd]
  change |LinearMap.det L| = 1
  nlinarith only [ha, abs_nonneg (LinearMap.det L)]

/-- The absolute Jacobian of inversion is its conformal factor to the
power d, matching the change-of-variables formula for Lebesgue measure. -/
theorem abs_det_fderiv_sphereInversion (r : ℝ) {x : Vec d} (hx : x ≠ 0) :
    |(fderiv ℝ (sphereInversion r) x).det| = (r ^ 2 / vecNormSq x) ^ d := by
  rw [(hasFDerivAt_sphereInversion r hx).fderiv, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, abs_mul,
    show Module.finrank ℝ (Vec d) = d by simp [Vec]]
  change _ * |(normalReflection x).det| = _
  rw [abs_det_normalReflection hx, mul_one,
    abs_of_nonneg (pow_nonneg (div_nonneg (sq_nonneg r) (vecNormSq_nonneg x)) _)]

end

end IsotropicDrift.Foundations.Neumann
