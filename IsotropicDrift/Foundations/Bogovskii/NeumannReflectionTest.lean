/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.InversionLp
public import IsotropicDrift.Foundations.Bogovskii.InversionGradient
public import PDEFoundation.Sobolev.WeakDerivative

/-!
# The reflected Neumann test

Pulling an ambient test on the enlarged ball through
the inverse sphere produces an arbitrary-trace test on the unit ball.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Pullback of an enlarged-ball test by inversion, with its smooth
value at the origin filled in by the constant zero. -/
@[expose] noncomputable def reflectedNeumannTest {d : ℕ} {b : ℝ}
    (φ : WeakTestFunction (euclideanBall (0 : Vec d) (Real.sqrt b))) (x : Vec d) : ℝ :=
  if x = 0 then 0 else φ (sphereInversion x)

private theorem reflectedNeumannTest_eventuallyEq {d : ℕ} {b : ℝ}
    (φ : WeakTestFunction (euclideanBall (0 : Vec d) (Real.sqrt b))) {x : Vec d} (hx : x ≠ 0) :
    reflectedNeumannTest φ =ᶠ[𝓝 x] φ.toFun ∘ sphereInversion := by
  have hf := isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set (Vec d)) from hx)
  filter_upwards [hf] with y hy
  exact ite_eq_right hy

private theorem reflectedNeumannTest_eq_zero_near_origin {d : ℕ} {b : ℝ} (hb : 1 < b)
    (φ : WeakTestFunction (euclideanBall (0 : Vec d) (Real.sqrt b))) :
    reflectedNeumannTest φ =ᶠ[𝓝 (0 : Vec d)] 0 := by
  have hq : Continuous (vecNormSq (d := d)) := by unfold vecNormSq vecDot; fun_prop
  have hbp := zero_lt_one.trans hb
  have h₀ : (0 : Vec d) ∈ vecNormSq ⁻¹' Iio (b⁻¹) := by
    change vecNormSq (0 : Vec d) < b⁻¹
    rw [vecNormSq_eq_zero_iff.mpr rfl]
    exact inv_pos.mpr hbp
  filter_upwards [(isOpen_Iio.preimage hq).mem_nhds h₀] with x hx
  by_cases hx0 : x = 0
  · exact ite_eq_left hx0
  · rw [reflectedNeumannTest, ite_eq_right hx0]
    change φ (sphereInversion x) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have he := φ.tsupport_subset h
    change euclideanSqDist (sphereInversion x) 0 < Real.sqrt b ^ 2 at he
    have hInv : (vecNormSq x)⁻¹ < b := by
      simpa only [euclideanSqDist, sub_zero, vecNormSq_sphereInversion, Real.sq_sqrt hbp.le] using he
    have hQ : 0 < vecNormSq x := (vecNormSq_nonneg _).lt_of_ne
      (Ne.symm (vecNormSq_eq_zero_iff.not.mpr hx0))
    have hC := (inv_lt_inv₀ (inv_pos.mpr hbp) hQ).mpr hx
    rw [inv_inv] at hC
    linarith

/-- The reflected test is globally smooth. -/
theorem contDiff_reflectedNeumannTest {d : ℕ} {b : ℝ} (hb : 1 < b)
    (φ : WeakTestFunction (euclideanBall (0 : Vec d) (Real.sqrt b))) :
    ContDiff ℝ (⊤ : ℕ∞) (reflectedNeumannTest φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq (reflectedNeumannTest_eq_zero_near_origin hb φ)
  · have h := contDiffOn_sphereInversion.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
    exact (φ.contDiff.contDiffAt.comp x h).congr_of_eventuallyEq (reflectedNeumannTest_eventuallyEq φ hx)

/-- Away from the origin, the reflected test has the inversion chain rule. -/
theorem classicalGradient_reflectedNeumannTest {d : ℕ} {b : ℝ}
    (φ : WeakTestFunction (euclideanBall (0 : Vec d) (Real.sqrt b))) {x : Vec d} (hx : x ≠ 0) :
    classicalGradient (reflectedNeumannTest φ) x = inversionGradient (classicalGradient φ.toFun) x := by
  have he := reflectedNeumannTest_eventuallyEq φ hx
  have hI := (contDiffOn_sphereInversion.contDiffAt
    (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have hd := (φ.contDiff.differentiable (by simp) (sphereInversion x)).comp x hI
  have hd' := (hd.hasFDerivAt.congr_of_eventuallyEq he).fderiv
  have hgrad : classicalGradient (reflectedNeumannTest φ) x = classicalGradient (φ.toFun ∘ sphereInversion) x := by
    ext i
    rw [classicalGradient_apply, classicalGradient_apply, hd']
  rw [hgrad, classicalGradient_comp_sphereInversion hx (φ.contDiff.differentiable (by simp) _)]

/-- In the unit ball, the reflected test gradient is supported in
the inner collar. -/
theorem classicalGradient_reflectedNeumannTest_eq_zero {d : ℕ} {b : ℝ}
    (hb : 1 < b) (φ : WeakTestFunction (euclideanBall (0 : Vec d) (Real.sqrt b)))
    {x : Vec d} (hx : x ∈ euclideanBall (0 : Vec d) 1) (hxo : x ∉ innerSphereCollar b) :
    classicalGradient (reflectedNeumannTest φ) x = 0 := by
  by_cases hx₀ : x = 0
  · subst x
    have he := reflectedNeumannTest_eq_zero_near_origin hb φ
    have hd := (hasFDerivAt_const (𝕜 := ℝ) (0 : Vec d) (c := (0 : ℝ))).congr_of_eventuallyEq he
    ext i
    rw [classicalGradient_apply, hd.fderiv]
    rfl
  have hbp := zero_lt_one.trans hb
  have hxq : 0 < vecNormSq x := (vecNormSq_nonneg _).lt_of_ne
    (Ne.symm (vecNormSq_eq_zero_iff.not.mpr hx₀))
  have hq₁ : vecNormSq x < 1 := by
    simpa only [euclideanBall, Set.mem_ofPred_eq, euclideanSqDist, sub_zero, one_pow] using hx
  have hq₂ : vecNormSq x ≤ b⁻¹ := le_of_not_gt (fun h => hxo ⟨h, hq₁⟩)
  have hInv : b ≤ (vecNormSq x)⁻¹ := by
    conv_lhs => rw [← inv_inv b]
    exact (inv_le_inv₀ (inv_pos.mpr hbp) hxq).mpr hq₂
  have hnot : sphereInversion x ∉ tsupport φ.toFun := by
    intro h
    have hw := φ.tsupport_subset h
    have hw' : (vecNormSq x)⁻¹ < b := by
      simpa only [euclideanBall, Set.mem_ofPred_eq, euclideanSqDist, sub_zero,
        vecNormSq_sphereInversion, Real.sq_sqrt hbp.le] using hw
    exact (not_lt_of_ge hInv) hw'
  have hD : classicalGradient φ.toFun (sphereInversion x) = 0 := by
    ext i
    rw [classicalGradient_apply, fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot]
    rfl
  rw [classicalGradient_reflectedNeumannTest φ hx₀]
  have he : matVecMul (radialReflectionMatrix x) (0 : Vec d) = 0 := Matrix.mulVec_zero _
  simp only [inversionGradient, hD, he, smul_zero]

end IsotropicDrift.Foundations.Bogovskii
