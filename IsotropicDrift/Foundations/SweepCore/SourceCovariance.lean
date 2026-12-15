/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.OneBallOperator
public import IsotropicDrift.Foundations.SweepCore.MotionFields

/-!
# Covariance of the balanced source and segment current

The mean subtraction and ray integral in Section 8 commute with
the volume-preserving point action.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction Bogovskii DeRham

variable {d : ℕ} {O : Mat d} (hO : Homogenization.IsSignedPermutationMatrix O)
variable (z : Fin d → ℤ)

local notation "T" => sweepMotion hO z

private theorem density_sweepMotion (Z : Set (Vec d)) (x : Vec d) :
    sweepCenterDensity (T '' Z) (T x) = sweepCenterDensity Z x := by
  unfold sweepCenterDensity
  rw [measure_sweepMotion_image hO z]
  by_cases hx : x ∈ Z
  · rw [indicator_of_mem hx, indicator_of_mem (mem_image_of_mem T hx)]
  · have hh : T x ∉ T '' Z := fun he => hx ((T).injective.mem_set_image.mp he)
    rw [indicator_of_notMem hx, indicator_of_notMem hh]

/-- The selected root and parent scalar sources commute with the
action on the field and the three geometric sets. -/
theorem sweepBallSource_covariant (U Ω Z : Set (Vec d)) (s : Vec d → ℝ) :
    sweepBallSource (T '' U) (T '' Ω) (T '' Z) (actScalar O z s) =
      actScalar O z (sweepBallSource U Ω Z s) := by
  classical
  by_cases he : Ω = ∅
  · rw [sweepBallSource, sweepBallSource, he, image_empty, ite_eq_left rfl, ite_eq_left rfl]
  · have he' : T '' Ω ≠ ∅ := fun h => he (Set.image_eq_empty.mp h)
    rw [sweepBallSource, sweepBallSource, ite_eq_right he', ite_eq_right he]
    let f := (U \ Ω).indicator s
    let g := ((T '' U) \ (T '' Ω)).indicator (actScalar O z s)
    have hfg (x : Vec d) : g (T x) = f x := by
      by_cases hx : x ∈ U \ Ω
      · have hy : T x ∈ (T '' U) \ (T '' Ω) :=
          ⟨mem_image_of_mem T hx.1, fun h => hx.2 ((T).injective.mem_set_image.mp h)⟩
        unfold f g
        rw [indicator_of_mem hx, indicator_of_mem hy, actScalar_sweepMotion hO z]
      · have hy : T x ∉ (T '' U) \ (T '' Ω) :=
          fun h => hx ⟨(T).injective.mem_set_image.mp h.1, fun e => h.2 (mem_image_of_mem T e)⟩
        unfold f g
        rw [indicator_of_notMem hx, indicator_of_notMem hy]
    have hi : (∫ x in T '' U, g x) = ∫ y in U, f y := by
      rw [integral_sweepMotion_image hO z]
      simp_rw [hfg]
    funext y
    obtain ⟨x, rfl⟩ := (T).surjective y
    rw [actScalar_sweepMotion hO z]
    change g (T x) - (∫ y in T '' U, g y) * sweepCenterDensity (T '' Z) (T x) =
      f x - (∫ y in U, f y) * sweepCenterDensity Z x
    rw [hfg, hi, density_sweepMotion hO z]

private theorem bogovskiiKernel_sweepMotion (θ : Vec d → ℝ) (x y : Vec d)
    {σ : Equiv.Perm (Fin d)} {s : Fin d → ℝ}
    (hσ : ∀ i j, O i j = if i = σ j then s j else 0) (i : Fin d) :
    bogovskiiKernel (actScalar O z θ) (T x) (T y) (σ i) =
      s i * bogovskiiKernel θ x y i := by
  unfold bogovskiiKernel
  rw [show (∫ v in Ioi (0 : ℝ), (1 + v) ^ (d - 1) *
      actScalar O z θ (T x + v • (T x - T y))) =
      ∫ v in Ioi (0 : ℝ), (1 + v) ^ (d - 1) * θ (x + v • (x - y)) by
    simp_rw [← sweepMotion_add_smul_sub hO z x y, actScalar_sweepMotion hO z]]
  rw [sweepMotion_sub hO z, Pi.smul_apply, Pi.smul_apply, matVecMul_signed_apply hσ]
  simp only [smul_eq_mul]
  ring

include hO in
/-- The vector segment current of transported data is the transported
segment current. -/
theorem sweepSegmentCurrent_covariant (θ f : Vec d → ℝ) :
    bogovskiiCurrent (actScalar O z θ) (actScalar O z f) = actVec O z (bogovskiiCurrent θ f) := by
  have h := hO
  obtain ⟨σ, s, _, hσ⟩ := h
  funext y
  obtain ⟨x, rfl⟩ := (T).surjective y
  rw [actVec_sweepMotion hO z]
  funext j
  obtain ⟨i, rfl⟩ := σ.surjective j
  rw [matVecMul_signed_apply hσ]
  unfold bogovskiiCurrent kernelIntegral
  have hU : T '' (univ : Set (Vec d)) = univ := by rw [image_univ, range_eq_univ.mpr (T).surjective]
  conv_lhs => rw [← setIntegral_univ, ← hU, integral_sweepMotion_image hO z]
  simp_rw [actScalar_sweepMotion hO z, bogovskiiKernel_sweepMotion hO z θ x _ hσ i,
    mul_assoc, integral_const_mul, setIntegral_univ]

/-- The selected segment response commutes with the action, in both
the root and non-root cases. -/
theorem sweepParentResponse_covariant (U Ω Z : Set (Vec d)) (s : Vec d → ℝ) :
    sweepParentResponse (T '' U) (T '' Ω) (T '' Z) (actScalar O z s) =
      actVec O z (sweepParentResponse U Ω Z s) := by
  classical
  by_cases he : Ω = ∅
  · rw [sweepParentResponse, sweepParentResponse, he, image_empty, ite_eq_left rfl, ite_eq_left rfl]
    funext y
    unfold actVec
    change (0 : Vec d) = O.mulVec 0
    rw [Matrix.mulVec_zero]
  · have he' : T '' Ω ≠ ∅ := fun h => he (Set.image_eq_empty.mp h)
    rw [sweepParentResponse, sweepParentResponse, ite_eq_right he', ite_eq_right he,
      sweepBallSource_covariant hO z]
    have hg : actScalar O z s - actScalar O z (sweepBallSource U Ω Z s) =
        actScalar O z (s - sweepBallSource U Ω Z s) := rfl
    have hZ : sweepCenterDensity (T '' Z) = actScalar O z (sweepCenterDensity Z) := by
      funext y
      obtain ⟨x, rfl⟩ := (T).surjective y
      rw [actScalar_sweepMotion hO z, density_sweepMotion hO z]
    rw [hg, hZ, sweepSegmentCurrent_covariant hO z]

end IsotropicDrift.Foundations.SweepCore
