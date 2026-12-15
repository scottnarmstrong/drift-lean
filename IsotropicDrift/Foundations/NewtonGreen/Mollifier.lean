/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.TruncatedGradient
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # The manuscript's radial exponential mollifier

This instantiates the shell, distributional and gradient estimates at the
normalized bump of Section 2 of an earlier version.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE

noncomputable section

variable {d : ℕ}

/-- The unnormalized exponential bump on the unit ball. -/
def radialMollifierBump (y : Vec d) : ℝ :=
  expNegInvGlue (1 - vecNormSq y)

private theorem rawMollifier_smooth : ContDiff ℝ (⊤ : ℕ∞) (radialMollifierBump (d := d)) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_vecNormSq)

private theorem rawMollifier_compact : HasCompactSupport (radialMollifierBump (d := d)) := by
  refine HasCompactSupport.intro (isCompact_euclideanClosedBall 0 zero_le_one) fun y hy => ?_
  apply expNegInvGlue.zero_of_nonpos
  change ¬vecNormSq (y - 0) ≤ 1 ^ 2 at hy
  simp only [sub_zero, one_pow, not_le] at hy
  linarith

/-- Reciprocal of the unit exponential bump mass. -/
def radialMollifierNormalizer (d : ℕ) : ℝ :=
  (∫ y : Vec d, radialMollifierBump y)⁻¹

/-- The normalizer of the manuscript's unit mollifier is strictly positive. -/
theorem radialMollifierNormalizer_pos (d : ℕ) : 0 < radialMollifierNormalizer d := by
  unfold radialMollifierNormalizer
  apply inv_pos.mpr
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero rawMollifier_smooth.continuous
    rawMollifier_compact (fun _ => expNegInvGlue.nonneg _)
    (by
      have h : 0 < radialMollifierBump (0 : Vec d) := by
        unfold radialMollifierBump
        apply expNegInvGlue.pos_of_pos
        simp [vecNormSq, vecDot]
      exact h.ne')

/-- The squared-radius profile of the manuscript's scaled mollifier. -/
def radialMollifierProfile (d : ℕ) (S t : ℝ) : ℝ :=
  S⁻¹ ^ d * radialMollifierNormalizer d * expNegInvGlue (1 - S⁻¹ ^ 2 * t)

/-- The manuscript's unit-mass exponential bump dilated to a round ball of radius `S`. -/
def radialMollifier (S : ℝ) (y : Vec d) : ℝ :=
  radialMollifierProfile d S (vecNormSq y)

/-- The squared-radius profile is smooth. -/
theorem contDiff_radialMollifierProfile (d : ℕ) (S : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialMollifierProfile d S) := by
  unfold radialMollifierProfile
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The mollifier is smooth as a function on native vectors. -/
theorem contDiff_radialMollifier (d : ℕ) (S : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialMollifier (d := d) S) :=
  (contDiff_radialMollifierProfile d S).comp contDiff_vecNormSq

/-- The profile vanishes from the squared support radius onward. -/
theorem radialMollifierProfile_eq_zero (d : ℕ) {S t : ℝ} (hS : 0 < S) (ht : S ^ 2 ≤ t) :
    radialMollifierProfile d S t = 0 := by
  have h : 1 ≤ S⁻¹ ^ 2 * t := calc
    1 = S⁻¹ ^ 2 * S ^ 2 := by rw [← mul_pow, inv_mul_cancel₀ hS.ne', one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
  rw [radialMollifierProfile, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h), mul_zero]

/-- For a positive scale the normalized bump is nonnegative. -/
theorem radialMollifier_nonneg {S : ℝ} (hS : 0 < S) (y : Vec d) :
    0 ≤ radialMollifier S y :=
  mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hS.le) _)
    (radialMollifierNormalizer_pos d).le) (expNegInvGlue.nonneg _)

/-- The mollifier has compact support in the closed radius-(S) ball. -/
theorem hasCompactSupport_radialMollifier (d : ℕ) {S : ℝ} (hS : 0 < S) :
    HasCompactSupport (radialMollifier (d := d) S) := by
  refine HasCompactSupport.intro (isCompact_euclideanClosedBall 0 hS.le) fun y hy => ?_
  change ¬ vecNormSq (y - 0) ≤ S ^ 2 at hy
  rw [sub_zero] at hy
  exact radialMollifierProfile_eq_zero d hS (le_of_lt (lt_of_not_ge hy))

/-- The exponential bump is positive on the entire open ball, so its support
as a nonzero set is exactly the open ball. -/
theorem support_radialMollifier_eq_ball (d : ℕ) {S : ℝ} (hS : 0 < S) :
    Function.support (radialMollifier (d := d) S) = euclideanBall 0 S := by
  have hcoef : S⁻¹ ^ d * radialMollifierNormalizer d ≠ 0 :=
    (mul_pos (pow_pos (inv_pos.mpr hS) _) (radialMollifierNormalizer_pos d)).ne'
  ext y
  change S⁻¹ ^ d * radialMollifierNormalizer d * expNegInvGlue (1 - S⁻¹ ^ 2 * vecNormSq y) ≠ 0 ↔
    vecNormSq (y - 0) < S ^ 2
  rw [sub_zero, mul_ne_zero_iff, and_iff_right hcoef, ne_eq, expNegInvGlue.zero_iff_nonpos, not_le,
    sub_pos, inv_pow, inv_mul_eq_div, div_lt_iff₀ (sq_pos_of_pos hS), one_mul]

/-- The topological support of the manuscript's scaled mollifier is the closed radius-(S) ball. -/
theorem tsupport_radialMollifier_eq_closedBall (d : ℕ) {S : ℝ} (hS : 0 < S) :
    tsupport (radialMollifier (d := d) S) = euclideanClosedBall 0 S := by
  change closure (Function.support (radialMollifier (d := d) S)) = _
  rw [support_radialMollifier_eq_ball d hS]
  apply Subset.antisymm
  · apply closure_minimal _ (isClosed_euclideanClosedBall _ _)
    intro x hx
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mpr
      ((mem_euclideanBall_iff_vecEuclideanNorm_lt hS).mp hx).le
  · intro x hx
    have hc : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[<] (1 : ℝ)) (𝓝 x) := by
      simpa only [one_smul] using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    have hp : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 < t :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hp] with t ht' ht₀
    have hx' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mp hx
    rw [sub_zero] at hx'
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hS, sub_zero, vecEuclideanNorm_smul,
      abs_of_pos ht₀]
    exact (mul_le_mul_of_nonneg_left hx' ht₀.le).trans_lt (by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (show t < 1 from ht') hS)

/-- The positive-radius mollifier has mass one. -/
theorem integral_radialMollifier (d : ℕ) {S : ℝ} (hS : 0 < S) :
    ∫ y : Vec d, radialMollifier S y = 1 := by
  have he (y : Vec d) :
      radialMollifier S y = (S⁻¹ ^ d * radialMollifierNormalizer d) * radialMollifierBump (S⁻¹ • y) := by
    rw [radialMollifier, radialMollifierProfile, radialMollifierBump, vecNormSq_smul]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume radialMollifierBump hS.le]
  have hdim : Module.finrank ℝ (Vec d) = d := by simp [Vec]
  have hmass : (∫ y : Vec d, radialMollifierBump y) ≠ 0 :=
    fun h => (radialMollifierNormalizer_pos d).ne' (by simp [radialMollifierNormalizer, h])
  rw [hdim, smul_eq_mul, radialMollifierNormalizer, inv_pow]
  field_simp

/-- A scale-independent bound for (S^dPhi_S). -/
theorem radialMollifier_le {S : ℝ} (hS : 0 < S) (y : Vec d) :
    |radialMollifier S y| ≤
      (radialMollifierNormalizer d * expNegInvGlue 1) * S ^ (-(d : ℝ)) := by
  rw [abs_of_nonneg (radialMollifier_nonneg hS y), radialMollifier, radialMollifierProfile]
  have harg : 1 - S⁻¹ ^ 2 * vecNormSq y ≤ 1 :=
    sub_le_self _ (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg y))
  have hr := expNegInvGlue.monotone harg
  calc
    _ ≤ S⁻¹ ^ d * radialMollifierNormalizer d * expNegInvGlue 1 :=
      mul_le_mul_of_nonneg_left hr
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr hS.le) _) (radialMollifierNormalizer_pos d).le)
    _ = _ := by rw [Real.rpow_neg hS.le, Real.rpow_natCast, inv_pow]; ring

/-- Newton's theorem for the manuscript's mollifier (Phi_S). -/
theorem fundamentalPotential_radialMollifier_eq (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    {x : Vec d} (hx : S < vecEuclideanNorm x) :
    fundamentalPotential (radialMollifier S) x = fundamental x :=
  integral_fundamental_radial_eq hd (contDiff_radialMollifierProfile d S).continuous hS
    (fun _ ht => radialMollifierProfile_eq_zero d hS ht) (integral_radialMollifier d hS) hx

/-- Newton's identity at every point outside the topological support of the mollifier. -/
theorem fundamentalPotential_radialMollifier_eq_off_support (hd : 3 ≤ d) {S : ℝ}
    (hS : 0 < S) {x : Vec d} (hx : x ∉ tsupport (radialMollifier S)) :
    fundamentalPotential (radialMollifier S) x = fundamental x := by
  rw [tsupport_radialMollifier_eq_closedBall d hS,
    mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero, not_le] at hx
  exact fundamentalPotential_radialMollifier_eq hd hS hx

/-- The weak equation for the manuscript's truncated fundamental solution. -/
theorem integral_truncatedFundamental_radialMollifier_neg_laplacian (hd : 3 ≤ d)
    {S : ℝ} (hS : 0 < S) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    (∫ y, truncatedFundamental (radialMollifier S) y * (-euclideanCoordLaplacian f y)) =
      f 0 - ∫ y, radialMollifier S y * f y :=
  integral_truncatedFundamental_neg_laplacian hd (contDiff_radialMollifier d S)
    (hasCompactSupport_radialMollifier d hS) hf hfc

/-- Subcritical gradient bound for the manuscript's truncated fundamental solution.
Its constant depends only on the dimension and the exponent. -/
theorem eLpNorm_truncatedFundamental_radialMollifier_deriv_le (hd : 3 ≤ d) {q : ℝ} (hq : 0 < q)
    (hsub : ((d : ℝ) - 1) * q < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ i : Fin d,
      eLpNorm (euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)))
        (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (C * S ^ (1 - (d : ℝ) + (d : ℝ) / q)) := by
  obtain ⟨C, hC, hbound⟩ := eLpNorm_truncatedFundamental_deriv_le hd hq hsub
  let A := radialMollifierNormalizer d * expNegInvGlue 1
  have hA : 0 ≤ A := mul_nonneg (radialMollifierNormalizer_pos d).le (expNegInvGlue.nonneg _)
  exact ⟨C * (1 + A), by positivity, fun {S} hS i => hbound hS hA
    (contDiff_radialMollifierProfile d S).continuous
    (fun _ ht => radialMollifierProfile_eq_zero d hS ht)
    (integral_radialMollifier d hS) (contDiff_radialMollifier d S) (radialMollifier_le hS) i⟩

end

end IsotropicDrift.Foundations.NewtonGreen
