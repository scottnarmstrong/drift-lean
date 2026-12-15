/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.NeumannReflectedFlux

/-!
# Change of variables in the reflected weak equation

The exterior weak pairing pulls back to a test on the
inner collar. This test can be used on the entire unit ball.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem vecDot_smul_right {d : ℕ} (u v : Vec d) (a : ℝ) :
    vecDot u (a • v) = a * vecDot u v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem vecDot_smul_left {d : ℕ} (u v : Vec d) (a : ℝ) :
    vecDot (a • u) v = a * vecDot u v := by
  rw [vecDot_comm, vecDot_smul_right, vecDot_comm]

private theorem vecDot_radialReflection_comm {d : ℕ} (x u v : Vec d) :
    vecDot u (matVecMul (radialReflectionMatrix x) v) =
      vecDot (matVecMul (radialReflectionMatrix x) u) v := by
  have hs (j i : Fin d) : radialReflectionMatrix x j i = radialReflectionMatrix x i j := by
    simp only [radialReflectionMatrix, Matrix.sub_apply, Matrix.smul_apply,
      radialProjectionMatrix_apply, Matrix.one_apply, eq_comm, mul_comm]
  simp only [vecDot, matVecMul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]
  ring

private theorem vecDot_weightedInversionGradient_eq {d : ℕ}
    {b : ℝ}
    (φ : WeakTestFunction (euclideanBall (0 : Vec d) (Real.sqrt b)))
    (F : Vec d → Vec d) {x : Vec d} (hx : x ∈ outerSphereCollar b) :
    vecDot (exteriorNeumannWeight x • inversionGradient F x) (φ.grad x) =
      ((vecNormSq x)⁻¹) ^ d *
        vecDot (F (sphereInversion x))
          (classicalGradient (reflectedNeumannTest φ) (sphereInversion x)) := by
  have hxq : 1 < vecNormSq x := hx.1
  have hx₀ : x ≠ 0 := fun h => by rw [vecNormSq_eq_zero_iff.mpr h] at hxq; linarith
  have hxI₀ : sphereInversion x ≠ 0 := by
    intro h
    have hq := vecNormSq_sphereInversion x
    rw [h, vecNormSq_eq_zero_iff.mpr rfl] at hq
    exact (inv_ne_zero (vecNormSq_eq_zero_iff.not.mpr hx₀)) hq.symm
  rw [classicalGradient_reflectedNeumannTest φ hxI₀]
  simp only [exteriorNeumannWeight, inversionGradient, sphereInversion_involutive _,
    radialReflectionMatrix_sphereInversion hx₀, vecNormSq_sphereInversion, inv_inv,
    vecDot_smul_left, vecDot_smul_right, vecDot_radialReflection_comm]
  have hg : classicalGradient φ.toFun x = φ.grad x := rfl
  rw [hg]
  field_simp [vecNormSq_eq_zero_iff.not.mpr hx₀]

/-- For any native field, the exterior reflected flux pairing equals the
pairing against the reflected test on the original inner collar. -/
theorem setIntegral_reflectedNeumannFlux_outer {d : ℕ} {b : ℝ} (hb : 1 < b)
    (φ : WeakTestFunction (euclideanBall (0 : Vec d) (Real.sqrt b))) (F : Vec d → Vec d) :
    (∫ x in outerSphereCollar b, vecDot (reflectedNeumannFlux F x) (φ.grad x)) =
      ∫ x in innerSphereCollar b, vecDot (F x) (classicalGradient (reflectedNeumannTest φ) x) := by
  have hO := (isOpen_outerSphereCollar (d := d) b).measurableSet
  have hO₀ : (0 : Vec d) ∉ outerSphereCollar b := by
    intro h
    have hq : 1 < vecNormSq (0 : Vec d) := h.1
    rw [vecNormSq_eq_zero_iff.mpr rfl] at hq
    linarith
  rw [← image_sphereInversion_outerSphereCollar hb,
    integral_image_sphereInversion hO hO₀]
  apply setIntegral_congr_fun hO
  intro x hx
  change vecDot (reflectedNeumannFlux F x) (φ.grad x) = _
  rw [reflectedNeumannFlux, ite_eq_right (not_le.mpr hx.1)]
  exact vecDot_weightedInversionGradient_eq φ F hx

/-- In the inner ball, the collar pairing can be extended over the whole
unit ball because the pulled-back test gradient vanishes elsewhere. -/
theorem setIntegral_reflectedNeumannTest_inner {d : ℕ} {b : ℝ} (hb : 1 < b)
    (φ : WeakTestFunction (euclideanBall (0 : Vec d) (Real.sqrt b))) (F : Vec d → Vec d) :
    (∫ x in innerSphereCollar b, vecDot (F x) (classicalGradient (reflectedNeumannTest φ) x)) =
      ∫ x in euclideanBall (0 : Vec d) 1, vecDot (F x)
        (classicalGradient (reflectedNeumannTest φ) x) := by
  have hI := (isOpen_innerSphereCollar (d := d) b).measurableSet
  have hμ : (volumeOn (euclideanBall (0 : Vec d) 1)).restrict (innerSphereCollar b) =
      volumeOn (innerSphereCollar b) := by
    rw [volumeOn, Measure.restrict_restrict hI, inter_eq_left.mpr innerSphereCollar_subset_unitBall]
  change (∫ x, vecDot (F x) (classicalGradient (reflectedNeumannTest φ) x)
    ∂volumeOn (innerSphereCollar b)) = _
  rw [← hμ, ← integral_indicator hI]
  apply setIntegral_congr_fun (measurableSet_euclideanBall (0 : Vec d) 1)
  intro x hx
  by_cases h : x ∈ innerSphereCollar b
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    dsimp only
    rw [classicalGradient_reflectedNeumannTest_eq_zero hb φ hx h]
    symm
    simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

end IsotropicDrift.Foundations.Bogovskii
