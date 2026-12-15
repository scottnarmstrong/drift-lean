/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.SphereCollar
public import IsotropicDrift.Foundations.Neumann.SmoothPullback
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Weak pairings transported across a spherical wall

The reflected Neumann identity in Section 4 of an earlier version, uses
the conformal factor of inversion to transport scalar data and products
of two gradients.
-/

@[expose] public section

open PDE MeasureTheory Set

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

noncomputable section

/-- The conformal scale of inversion in a sphere of radius r. -/
def inversionFactor (r : ℝ) (x : Vec d) : ℝ :=
  r ^ 2 / vecNormSq x

/-- The conformal scale is positive off the center for a nonzero radius. -/
theorem inversionFactor_pos {r : ℝ} (hr : r ≠ 0) {x : Vec d} (hx : x ≠ 0) :
    0 < inversionFactor r x := by
  apply div_pos (sq_pos_of_ne_zero hr)
  exact lt_of_le_of_ne (vecNormSq_nonneg x) (Ne.symm fun h => hx (vecNormSq_eq_zero_iff.mp h))

/-- The conformal scales of the forward and inverse changes of variables
are reciprocal. -/
theorem inversionFactor_sphereInversion {r : ℝ} (hr : r ≠ 0) {x : Vec d} (hx : x ≠ 0) :
    inversionFactor r (sphereInversion r x) = (inversionFactor r x)⁻¹ := by
  have hn : vecNormSq x ≠ 0 := fun h => hx (vecNormSq_eq_zero_iff.mp h)
  rw [inversionFactor, sphereInversion, vecNormSq_smul, inversionFactor]
  field_simp

private theorem vecDot_mul_right (s : ℝ) (v w : Vec d) : vecDot v (s • w) = s * vecDot v w := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem vecDot_mul_left (s : ℝ) (v w : Vec d) : vecDot (s • v) w = s * vecDot v w := by
  rw [vecDot_comm (s • v), vecDot_mul_right, vecDot_comm w]

/-- A nonzero multiple of the normal gives the same hyperplane reflection. -/
theorem normalReflection_smul_eq (s : ℝ) (hs : s ≠ 0) (x v : Vec d) (hx : x ≠ 0) :
    normalReflection (s • x) v = normalReflection x v := by
  rw [normalReflection_apply, normalReflection_apply, vecNormSq_smul, vecDot_mul_left, smul_smul]
  have hq : vecNormSq x ≠ 0 := fun h => hx (vecNormSq_eq_zero_iff.mp h)
  congr 2
  field_simp

private theorem normalReflection_sphereInversion {r : ℝ} (hr : r ≠ 0) {x : Vec d}
    (hx : x ≠ 0) (v : Vec d) : normalReflection (sphereInversion r x) v = normalReflection x v :=
  normalReflection_smul_eq _ (inversionFactor_pos hr hx).ne' _ _ hx

/-- Pullback of a vector field by sphere inversion uses the conformal
scale and the normal reflection. -/
theorem pullbackGradient_sphereInversion (r : ℝ) {x : Vec d} (hx : x ≠ 0)
    (G : Vec d → Vec d) :
    pullbackGradient (sphereInversion r) G x =
      inversionFactor r x • normalReflection x (G (sphereInversion r x)) := by
  funext i
  rw [pullbackGradient, (hasFDerivAt_sphereInversion r hx).fderiv, smul_apply,
    vecDot_mul_right, ← vecDot_normalReflection, vecDot_basisVec_right]
  rfl

/-- The exact integral change of variables for reciprocal collars. -/
theorem integral_on_reciprocal_shell {r a b : ℝ} (hr : r ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (g : Vec d → ℝ) :
    (∫ x in roundAnnulus 0 (r ^ 2 / b) (r ^ 2 / a), g x) =
      ∫ y in roundAnnulus 0 a b, (inversionFactor r y) ^ d * g (sphereInversion r y) := by
  let U := roundAnnulus (0 : Vec d) a b
  rw [← sphereInversion_image_roundAnnulus hr ha hb]
  have hD (x : Vec d) (hx : x ∈ U) :
      HasFDerivWithinAt (sphereInversion r) (fderiv ℝ (sphereInversion r) x) U x :=
    (hasFDerivAt_sphereInversion r
      (ne_zero_of_mem_positive_shell ha hx)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hInj : InjOn (sphereInversion (d := d) r) U :=
    (Function.Involutive.injective (sphereInversion_sphereInversion r hr)).injOn
  refine (integral_image_eq_integral_abs_det_fderiv_smul volume
    (isOpen_roundAnnulus 0 a b).measurableSet hD hInj g).trans ?_
  apply setIntegral_congr_fun (isOpen_roundAnnulus 0 a b).measurableSet
  intro y hy
  dsimp only
  rw [abs_det_fderiv_sphereInversion r (ne_zero_of_mem_positive_shell ha hy)]
  rfl

/-- Under the inverse change of variables, reflecting a scalar source with
the Jacobian weight transports it to the original datum. -/
theorem integral_reflected_scalar {r a b : ℝ} (hr : r ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (f φ : Vec d → ℝ) :
    (∫ x in roundAnnulus 0 (r ^ 2 / b) (r ^ 2 / a),
      (inversionFactor r x) ^ d * f (sphereInversion r x) * φ x) =
      ∫ y in roundAnnulus 0 a b, f y * φ (sphereInversion r y) := by
  rw [integral_on_reciprocal_shell hr ha hb]
  apply setIntegral_congr_fun (isOpen_roundAnnulus 0 a b).measurableSet
  intro y hy
  dsimp only
  have hy' := ne_zero_of_mem_positive_shell ha hy
  rw [sphereInversion_sphereInversion r hr, inversionFactor_sphereInversion hr hy', inv_pow]
  have hnn := (inversionFactor_pos hr hy').ne'
  field_simp

private theorem weighted_gradient_factor {s : ℝ} (hs : s ≠ 0) (hd : 2 ≤ d) :
    s ^ d * (s⁻¹ ^ (d - 2) * s⁻¹) = s := by
  rw [show d = (d - 2) + 2 by omega, pow_add, inv_pow]
  rw [show (d - 2 + 2 - 2) = d - 2 by omega]
  field_simp

/-- Under the inverse change of variables, the conformal weight transports
a reflected gradient or flux pairing to the pullback of the test. -/
theorem integral_reflected_gradient_pairing {r a b : ℝ} (hd : 2 ≤ d)
    (hr : r ≠ 0) (ha : 0 < a) (hb : 0 < b) (F P : Vec d → Vec d) :
    (∫ x in roundAnnulus 0 (r ^ 2 / b) (r ^ 2 / a),
      vecDot ((inversionFactor r x) ^ (d - 2) • pullbackGradient (sphereInversion r) F x) (P x)) =
      ∫ y in roundAnnulus 0 a b, vecDot (F y) (pullbackGradient (sphereInversion r) P y) := by
  rw [integral_on_reciprocal_shell hr ha hb]
  apply setIntegral_congr_fun (isOpen_roundAnnulus 0 a b).measurableSet
  intro y hy
  dsimp only
  have hy' := ne_zero_of_mem_positive_shell ha hy
  have hy'' : sphereInversion r y ≠ 0 := by
    intro h
    have hh := sphereInversion_sphereInversion r hr y
    rw [h] at hh
    exact hy' (hh.symm.trans (by simp only [sphereInversion, smul_zero]))
  rw [pullbackGradient_sphereInversion r hy'' F, pullbackGradient_sphereInversion r hy' P,
    sphereInversion_sphereInversion r hr, normalReflection_sphereInversion hr hy',
    inversionFactor_sphereInversion hr hy', smul_smul, vecDot_mul_left, vecDot_mul_right,
    vecDot_normalReflection, ← mul_assoc, weighted_gradient_factor (inversionFactor_pos hr hy').ne' hd]

end

end IsotropicDrift.Foundations.Neumann
