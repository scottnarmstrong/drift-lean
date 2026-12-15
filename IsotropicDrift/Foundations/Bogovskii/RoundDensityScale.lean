/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundKernelScale
import IsotropicDrift.Foundations.Bogovskii.AveragingDensity

/-!
# Smooth supported averaging densities on all round balls

Translating and dilating a fixed smooth unit-ball
density preserves its total mass.
-/

public section

open MeasureTheory Set
open scoped ContDiff Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Scaling preserves smoothness, compact support, and mass one. -/
theorem scaledRoundDensity_properties {d : ℕ} (c : Vec d) {R : ℝ} (hR : 0 < R)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) (hθ₁ : (∫ x, θ x) = 1) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledRoundDensity c R θ) ∧
      HasCompactSupport (scaledRoundDensity c R θ) ∧
      tsupport (scaledRoundDensity c R θ) ⊆ euclideanBall c R ∧
      (∫ x, scaledRoundDensity c R θ x) = 1 := by
  let e := DGNM.affineScale c hR.ne'
  let f := scaledRoundDensity c R θ
  have he (y : Vec d) : f (e y) = (R ^ d)⁻¹ * θ y := by
    change scaledRoundDensity c R θ (R • y + c) = _
    simp only [scaledRoundDensity, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
    unfold f scaledRoundDensity
    fun_prop
  have hs : tsupport f ⊆ Set.image e (tsupport θ) := by
    apply closure_minimal _ (e.isClosedMap _ (isClosed_tsupport θ))
    intro x hx
    refine ⟨e.symm x, subset_tsupport _ ?_, e.apply_symm_apply x⟩
    intro h
    apply hx
    rw [← e.apply_symm_apply x, he, h, mul_zero]
  have hfc : HasCompactSupport f :=
    (hθc.isCompact.image e.continuous).of_isClosed_subset (isClosed_tsupport f) hs
  have hfs : tsupport f ⊆ euclideanBall c R := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hs hx
    have h := (DGNM.affineScale_mem_euclideanBall_iff c hR 1 y).mpr (hθs hy)
    rwa [mul_one] at h
  refine ⟨hf, hfc, hfs, ?_⟩
  have h := DGNM.setIntegral_comp_affineScale_ball c hR 1 f
  change (∫ y in euclideanBall (0 : Vec d) 1, f (e y)) =
    (R ^ d)⁻¹ * ∫ z in euclideanBall c (R * 1), f z at h
  have h₁ : (∫ y in euclideanBall (0 : Vec d) 1, θ y) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => image_eq_zero_of_notMem_tsupport (fun hz => hy (hθs hz)))]
    exact hθ₁
  simp_rw [he, integral_const_mul, h₁, mul_one] at h
  have h₂ : (∫ z in euclideanBall c R, f z) = 1 := by
    apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero d hR.ne'))
    rw [mul_one]
    exact h.symm
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => image_eq_zero_of_notMem_tsupport (fun ht => hz (hfs ht)))).symm.trans h₂

end IsotropicDrift.Foundations.Bogovskii
