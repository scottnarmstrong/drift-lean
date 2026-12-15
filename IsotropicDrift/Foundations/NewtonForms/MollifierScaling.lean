/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.Mollifier

/-! # Scaled derivative bounds for the radial mollifier

`|∂ᵢΦ_S| ≤ C S^{-d-1}` and `|∂ᵢΦ_S(x') - ∂ᵢΦ_S(x)| ≤ C S^{-d-2} |x' - x|`,
the bounds on the test field `V = S Φ_S(x - ·) e` of Section 11.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

/-- The radial mollifier is the exact dilation of the unit mollifier. -/
theorem radialMollifier_scale (S : ℝ) (x : Vec d) :
    radialMollifier S x = S⁻¹ ^ d * radialMollifier 1 (S⁻¹ • x) := by
  unfold radialMollifier radialMollifierProfile
  rw [vecNormSq_smul]
  simp only [inv_one, one_pow, one_mul]
  ring

private theorem coordDeriv_radialMollifier_scale (S : ℝ) (i : Fin d)
    (x : Vec d) :
    euclideanCoordDeriv i (radialMollifier S) x =
      S⁻¹ ^ d * S⁻¹ * euclideanCoordDeriv i (radialMollifier 1) (S⁻¹ • x) := by
  have hf : radialMollifier (d := d) S =
      fun y => S⁻¹ ^ d * radialMollifier 1 (S⁻¹ • y) := funext (radialMollifier_scale S)
  have hd : DifferentiableAt ℝ (radialMollifier (d := d) 1) (S⁻¹ • x) :=
    (contDiff_radialMollifier d 1).differentiable (by simp) _
  have h : HasFDerivAt (fun y : Vec d => S⁻¹ ^ d * radialMollifier 1 (S⁻¹ • y))
      (S⁻¹ ^ d • (fderiv ℝ (radialMollifier 1) (S⁻¹ • x)).comp
        (S⁻¹ • ContinuousLinearMap.id ℝ (Vec d))) x :=
    (hd.hasFDerivAt.comp x
      ((ContinuousLinearMap.id ℝ (Vec d)).hasFDerivAt.const_smul S⁻¹)).const_mul _
  unfold euclideanCoordDeriv
  rw [hf, h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]
  ring

/-- Uniform scaled bounds for the first derivatives of the radial mollifier and
for their increments. -/
theorem exists_coordDeriv_radialMollifier_bounds (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ (i : Fin d) (x : Vec d),
      |euclideanCoordDeriv i (radialMollifier S) x| ≤ C * (S⁻¹ ^ d * S⁻¹) ∧
      ∀ x' : Vec d,
        |euclideanCoordDeriv i (radialMollifier S) x' -
            euclideanCoordDeriv i (radialMollifier S) x| ≤
          C * (S⁻¹ ^ d * S⁻¹ * S⁻¹) * vecEuclideanNorm (x' - x) := by
  let φ : Vec d → ℝ := radialMollifier 1
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_radialMollifier d 1
  have hφc : HasCompactSupport φ := hasCompactSupport_radialMollifier d one_pos
  have hD (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i φ) :=
    contDiff_euclideanCoordDeriv hφ i
  have hDc (i : Fin d) : HasCompactSupport (euclideanCoordDeriv i φ) :=
    hasCompactSupport_euclideanCoordDeriv hφc i
  have h0 (i : Fin d) := (hDc i).exists_bound_of_continuous (hD i).continuous
  have h1 (i : Fin d) := ((hDc i).fderiv ℝ).exists_bound_of_continuous
    ((hD i).continuous_fderiv (by simp))
  choose A hA using h0
  choose B hB using h1
  have hA0 (i : Fin d) : 0 ≤ A i := (norm_nonneg _).trans (hA i 0)
  have hB0 (i : Fin d) : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
  let C : ℝ := ∑ i, (A i + B i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => add_nonneg (hA0 i) (hB0 i)
  have hAC (i : Fin d) : A i ≤ C :=
    (le_add_of_nonneg_right (hB0 i)).trans (Finset.single_le_sum (f := fun i => A i + B i)
      (fun i _ => add_nonneg (hA0 i) (hB0 i)) (Finset.mem_univ i))
  have hBC (i : Fin d) : B i ≤ C :=
    (le_add_of_nonneg_left (hA0 i)).trans (Finset.single_le_sum (f := fun i => A i + B i)
      (fun i _ => add_nonneg (hA0 i) (hB0 i)) (Finset.mem_univ i))
  refine ⟨C, hC, fun {S} hS i x => ?_⟩
  have hs : 0 ≤ S⁻¹ := inv_nonneg.mpr hS.le
  have hc : 0 ≤ S⁻¹ ^ d * S⁻¹ := mul_nonneg (pow_nonneg hs _) hs
  constructor
  · rw [coordDeriv_radialMollifier_scale S, abs_mul, abs_of_nonneg hc, mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [← Real.norm_eq_abs]
    exact (hA i _).trans (hAC i)
  intro x'
  rw [coordDeriv_radialMollifier_scale S, coordDeriv_radialMollifier_scale S, ← mul_sub,
    abs_mul, abs_of_nonneg hc]
  have hlip : ‖euclideanCoordDeriv i φ (S⁻¹ • x') - euclideanCoordDeriv i φ (S⁻¹ • x)‖ ≤
      C * ‖S⁻¹ • x' - S⁻¹ • x‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hD i).differentiable (by simp) y)
      (fun y _ => (hB i y).trans (hBC i)) (mem_univ _) (mem_univ _)
  have hnorm : ‖S⁻¹ • x' - S⁻¹ • x‖ ≤ S⁻¹ * vecEuclideanNorm (x' - x) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs]
    refine mul_le_mul_of_nonneg_left ?_ hs
    refine (pi_norm_le_iff_of_nonneg (vecEuclideanNorm_nonneg _)).mpr fun k => ?_
    rw [Real.norm_eq_abs]
    exact abs_apply_le_vecEuclideanNorm (x' - x) k
  rw [Real.norm_eq_abs] at hlip
  refine (mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hnorm hC))
    hc).trans_eq ?_
  ring

end IsotropicDrift.Foundations.NewtonForms
