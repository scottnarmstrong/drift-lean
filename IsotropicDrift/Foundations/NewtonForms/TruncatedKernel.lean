/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
import IsotropicDrift.Foundations.CZ.TruncatedNewton
import IsotropicDrift.Foundations.NewtonGreen.Distribution
import IsotropicDrift.Foundations.NewtonGreen.KernelLp

/-! # The truncated Newton kernel `Γ_S = Γ - Γ * Φ_S`

Section 11 (the update, Definition `d.update`(iii) and the paragraph
*Partition and kernel*). Here `Φ_S` is `NewtonGreen.radialMollifier S`, the
radial exponential bump of integral one dilated to the ball of radius `S`, and
`Γ_S` is `NewtonGreen.truncatedFundamental (radialMollifier S)`.

* `-Δ Γ_S = δ₀ - Φ_S` as a distributional identity on `C_c^∞`;
* `Γ_S` vanishes outside the closed ball of radius `S`, is even and integrable;
* its classical derivative is its weak gradient on the whole space;
* `|∂ᵢ Γ_S(x)| ≤ C(d) |x|^{1-d}`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

/-- The radial mollifier is even. -/
theorem radialMollifier_neg (S : ℝ) (x : Vec d) :
    radialMollifier S (-x) = radialMollifier S x := by
  unfold radialMollifier
  rw [vecNormSq_neg]

/-- The truncated Newton kernel is even. -/
theorem truncatedFundamental_radialMollifier_neg (S : ℝ) (x : Vec d) :
    truncatedFundamental (radialMollifier S) (-x) =
      truncatedFundamental (radialMollifier S) x := by
  unfold truncatedFundamental fundamentalPotential
  rw [fundamental_neg, ← integral_neg_eq_self (fun y => fundamental (-x - y) *
    radialMollifier S y)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change fundamental (-x - -y) * radialMollifier S (-y) = fundamental (x - y) * radialMollifier S y
  rw [radialMollifier_neg, ← fundamental_neg (x - y)]
  congr 2
  abel

/-- The derivative of the truncated Newton kernel is odd. -/
theorem coordDeriv_truncatedFundamental_radialMollifier_neg (S : ℝ) (i : Fin d) (x : Vec d) :
    euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) (-x) =
      -euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) x := by
  let f : Vec d → ℝ := truncatedFundamental (radialMollifier S)
  have he : (fun y => f ((-1 : ℝ) • y)) = f := by
    funext y
    rw [neg_one_smul]
    exact truncatedFundamental_radialMollifier_neg S y
  have h : fderiv ℝ (fun y => f ((-1 : ℝ) • y)) x = (-1 : ℝ) • fderiv ℝ f ((-1 : ℝ) • x) :=
    fderiv_comp_smul (-1 : ℝ)
  rw [he, neg_one_smul ℝ x] at h
  change fderiv ℝ f (-x) (basisVec i) = -(fderiv ℝ f x (basisVec i))
  rw [h, smul_apply, smul_eq_mul, neg_one_mul, neg_neg]

/-- The distributional identity `-Δ Γ_S = δ₀ - Φ_S`, translated to an arbitrary
centre: `∫ Γ_S(y - x) (-Δψ)(y) dy = ψ(x) - ∫ Φ_S(y - x) ψ(y) dy`. -/
theorem integral_truncatedNewton_neg_laplacian_at (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (x : Vec d) :
    (∫ y, truncatedFundamental (radialMollifier S) (y - x) *
        (-euclideanCoordLaplacian ψ y)) =
      ψ x - ∫ y, radialMollifier S (y - x) * ψ y := by
  let f : Vec d → ℝ := fun w => ψ (w + x)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hψ.comp (contDiff_id.add contDiff_const)
  have hfc : HasCompactSupport f := hψc.comp_homeomorph (Homeomorph.addRight x)
  have hd1 (g : Vec d → ℝ) (i : Fin d) :
      euclideanCoordDeriv i (fun w => g (w + x)) = fun w => euclideanCoordDeriv i g (w + x) := by
    funext w
    unfold euclideanCoordDeriv
    rw [fderiv_comp_add_right]
  have hlap (w : Vec d) : euclideanCoordLaplacian f w = euclideanCoordLaplacian ψ (w + x) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change euclideanCoordDeriv i (euclideanCoordDeriv i f) w = _
    rw [show euclideanCoordDeriv i f = fun w => euclideanCoordDeriv i ψ (w + x) from hd1 ψ i,
      hd1]
    rfl
  have h := integral_truncatedFundamental_radialMollifier_neg_laplacian hd hS hf hfc
  simp only [hlap] at h
  have h₁ : (∫ y, truncatedFundamental (radialMollifier S) (y - x) *
        (-euclideanCoordLaplacian ψ y)) =
      ∫ w, truncatedFundamental (radialMollifier S) w *
        (-euclideanCoordLaplacian ψ (w + x)) := by
    rw [← integral_add_right_eq_self (fun y => truncatedFundamental (radialMollifier S) (y - x) *
      (-euclideanCoordLaplacian ψ y)) x]
    simp only [add_sub_cancel_right]
  have h₂ : (∫ y, radialMollifier S (y - x) * ψ y) = ∫ w, radialMollifier S w * f w := by
    rw [← integral_add_right_eq_self (fun y => radialMollifier S (y - x) * ψ y) x]
    simp only [add_sub_cancel_right, f]
  rw [h₁, h₂, h]
  simp only [f, zero_add]

/-- The truncated Newton kernel is integrable. -/
theorem integrable_truncatedNewton (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S) :
    Integrable (truncatedFundamental (radialMollifier (d := d) S)) volume := by
  have hsupp : tsupport (truncatedFundamental (radialMollifier (d := d) S)) ⊆
      euclideanClosedBall 0 S :=
    tsupport_truncatedFundamental_subset hd (contDiff_radialMollifierProfile d S).continuous hS
      (fun _ ht => radialMollifierProfile_eq_zero d hS ht) (integral_radialMollifier d hS)
  have hloc : LocallyIntegrable (truncatedFundamental (radialMollifier (d := d) S)) volume := by
    refine (locallyIntegrable_fundamental hd).sub ?_
    exact (contDiff_fundamentalPotential hd (contDiff_radialMollifier d S)
      (hasCompactSupport_radialMollifier d hS)).continuous.locallyIntegrable
  refine (integrableOn_iff_integrable_of_support_subset
    (s := euclideanClosedBall (0 : Vec d) S) ?_).mp
    (hloc.integrableOn_isCompact (isCompact_euclideanClosedBall 0 hS.le))
  exact (subset_tsupport _).trans hsupp

/-- The classical derivative of `Γ_S` is its weak gradient on the whole space. -/
theorem integral_truncatedNewton_mul_coordDeriv (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (i : Fin d) :
    (∫ w, truncatedFundamental (radialMollifier S) w * euclideanCoordDeriv i ψ w) =
      -∫ w, euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) w * ψ w := by
  let P : Vec d → ℝ := fundamentalPotential (radialMollifier S)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    contDiff_fundamentalPotential hd (contDiff_radialMollifier d S)
      (hasCompactSupport_radialMollifier d hS)
  have hDψ : Continuous (euclideanCoordDeriv i ψ) :=
    (contDiff_euclideanCoordDeriv hψ i).continuous
  have hDψc : HasCompactSupport (euclideanCoordDeriv i ψ) :=
    hasCompactSupport_euclideanCoordDeriv hψc i
  have hDP : Continuous (euclideanCoordDeriv i P) :=
    (contDiff_euclideanCoordDeriv hP i).continuous
  have h₁ : Integrable (fun w => fundamental w * euclideanCoordDeriv i ψ w) :=
    (locallyIntegrable_fundamental hd).integrable_smul_right_of_hasCompactSupport hDψ hDψc
  have h₂ : Integrable (fun w => P w * euclideanCoordDeriv i ψ w) :=
    (hP.continuous.mul hDψ).integrable_of_hasCompactSupport hDψc.mul_left
  have h₄ : Integrable (fun w => euclideanCoordDeriv i P w * ψ w) :=
    (hDP.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have h₅ : Integrable
      (fun w => euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) w * ψ w) :=
    (CZ.integrable_truncated_newton_gradient hd hS i).mul_bdd
      (c := (hψc.exists_bound_of_continuous hψ.continuous).choose)
      hψ.continuous.aestronglyMeasurable
      (Eventually.of_forall (hψc.exists_bound_of_continuous hψ.continuous).choose_spec)
  have hfund : (∫ w, fundamental w * euclideanCoordDeriv i ψ w) =
      ∫ w, newtonKernel w i * ψ w := by
    simpa only [sub_zero] using integral_fundamental_coordDeriv hd hψ hψc 0 i
  have hparts : (∫ w, P w * euclideanCoordDeriv i ψ w) =
      -∫ w, euclideanCoordDeriv i P w * ψ w :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := basisVec i) h₄ h₂
      ((hP.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left)
      (fun w _ => hP.differentiable (by simp) w) (fun w _ => hψ.differentiable (by simp) w)
  have hae : (fun w => newtonKernel w i * ψ w) =ᵐ[volume] fun w =>
      -(euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) w * ψ w) -
        euclideanCoordDeriv i P w * ψ w := by
    have : NeZero d := ⟨by omega⟩
    filter_upwards [(countable_singleton (0 : Vec d)).ae_notMem volume] with w hw
    have hw0 : w ≠ 0 := hw
    have hder : euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) w =
        -newtonKernel w i - euclideanCoordDeriv i P w := by
      change fderiv ℝ (fundamental - P) w (basisVec i) = _
      rw [fderiv_sub (hasFDerivAt_fundamental hd hw0).differentiableAt
        (hP.differentiable (by simp) w), sub_apply]
      change classicalGradient fundamental w i - _ = _
      rw [classicalGradient_fundamental hd hw0, Pi.neg_apply]
      rfl
    rw [hder]
    ring
  have hsub : (fun w => truncatedFundamental (radialMollifier S) w *
        euclideanCoordDeriv i ψ w) =
      fun w => fundamental w * euclideanCoordDeriv i ψ w - P w * euclideanCoordDeriv i ψ w := by
    funext w
    exact sub_mul _ _ _
  have h₆ : Integrable (fun w =>
      -(euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) w * ψ w)) := h₅.neg
  rw [hsub, integral_sub h₁ h₂, hfund, hparts, integral_congr_ae hae,
    integral_sub h₆ h₄, integral_neg]
  ring

/-- The pointwise bound `|∂ᵢ Γ_S(x)| ≤ C(d) |x|^{1-d}`, uniform in `S`. -/
theorem exists_abs_coordDeriv_truncatedNewton_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ (i : Fin d) {x : Vec d}, x ≠ 0 →
      |euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) x| ≤
        C * vecEuclideanNorm x ^ (1 - (d : ℝ)) := by
  obtain ⟨Cn, hCn, hn⟩ := eLpNorm_newtonKernel_ball (d := d) (by omega) (q := 1) one_pos (by simp)
  let A : ℝ := radialMollifierNormalizer d * expNegInvGlue 1
  have hA : 0 ≤ A := mul_nonneg (radialMollifierNormalizer_pos d).le (expNegInvGlue.nonneg _)
  have hω : 0 ≤ newtonConst d := newtonConst_nonneg
  refine ⟨newtonConst d + A * (Cn * 2), add_nonneg hω (mul_nonneg hA (by positivity)),
    fun {S} hS i {x} hx => ?_⟩
  have hr : 0 < vecEuclideanNorm x := vecEuclideanNorm_pos_iff.mpr hx
  have hpow : 0 ≤ vecEuclideanNorm x ^ (1 - (d : ℝ)) := Real.rpow_nonneg hr.le _
  by_cases hxS : S < vecEuclideanNorm x
  · have h0 : euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) x = 0 := by
      refine CZ.truncated_newton_gradient_eq_zero_off_ball hd hS i fun h => ?_
      rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero] at h
      exact absurd h (not_le.mpr hxS)
    rw [h0, abs_zero]
    exact mul_nonneg (add_nonneg hω (mul_nonneg hA (by positivity))) hpow
  rw [not_lt] at hxS
  rw [euclideanCoordDeriv_truncatedFundamental hd (contDiff_radialMollifier d S)
    (hasCompactSupport_radialMollifier d hS) i hx, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]
    exact (abs_apply_le_vecEuclideanNorm _ _).trans (vecEuclideanNorm_newtonKernel_le x)
  let B := euclideanBall x (2 * S)
  let E : Vec d → ℝ := fun y => vecEuclideanNorm (newtonKernel (y - x))
  have hE := hn x (2 * S) (by positivity)
  simp only [ENNReal.ofReal_one, div_one, sub_add_cancel, Real.rpow_one] at hE
  have hEm : AEStronglyMeasurable E (volume.restrict B) :=
    (measurable_vecEuclideanNorm.comp
      (measurable_newtonKernel.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  have hEi : IntegrableOn E B :=
    memLp_one_iff_integrable.mp (hE.trans_lt ENNReal.ofReal_lt_top)
  have hEb : (∫ y in B, E y) ≤ Cn * (2 * S) := by
    rw [eLpNorm_one_eq_lintegral_enorm hEm] at hE
    have hen (y : Vec d) : ‖E y‖ₑ = ENNReal.ofReal (E y) :=
      Real.enorm_of_nonneg (vecEuclideanNorm_nonneg _)
    simp_rw [hen] at hE
    rw [← ofReal_integral_eq_lintegral_ofReal hEi
      (Eventually.of_forall fun _ => vecEuclideanNorm_nonneg _)] at hE
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hE
  have hbound (y : Vec d) : |newtonKernel (x - y) i * radialMollifier S y| ≤
      B.indicator (fun y => A * S ^ (-(d : ℝ)) * E y) y := by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, abs_mul, mul_comm]
      refine mul_le_mul (radialMollifier_le hS y) ?_ (abs_nonneg _)
        (mul_nonneg hA (Real.rpow_nonneg hS.le _))
      refine (abs_apply_le_vecEuclideanNorm _ _).trans_eq ?_
      have hneg : newtonKernel (y - x) = -newtonKernel (x - y) := by
        unfold newtonKernel
        rw [vecEuclideanNorm_sub_comm y x, ← neg_sub x y, smul_neg]
      change vecEuclideanNorm (newtonKernel (x - y)) = vecEuclideanNorm (newtonKernel (y - x))
      rw [hneg, vecEuclideanNorm_neg]
    · have h0 : radialMollifier S y = 0 := by
        refine radialMollifierProfile_eq_zero d hS ?_
        by_contra h
        refine hy ?_
        rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * S)]
        have hys : vecEuclideanNorm y < S := by
          refine (sq_lt_sq₀ (vecEuclideanNorm_nonneg _) hS.le).mp ?_
          rw [vecEuclideanNorm_sq]
          exact not_le.mp h
        have htri := vecEuclideanNorm_add_le y (-x)
        rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at htri
        linarith only [htri, hys, hxS]
      rw [h0, mul_zero, abs_zero, indicator_of_notMem hy]
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have hI : Integrable (B.indicator (fun y => A * S ^ (-(d : ℝ)) * E y)) :=
    (integrable_indicator_iff hBm).mpr (hEi.const_mul _)
  have h1 : |∫ y, newtonKernel (x - y) i * radialMollifier S y| ≤
      A * S ^ (-(d : ℝ)) * (Cn * (2 * S)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hI (Eventually.of_forall fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact hbound y
    rw [integral_indicator hBm, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hEb (mul_nonneg hA (Real.rpow_nonneg hS.le _))
  refine h1.trans ?_
  have hSpow : S ^ (-(d : ℝ)) * S = S ^ (1 - (d : ℝ)) := by
    rw [show 1 - (d : ℝ) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hS.ne']
  have hd1 : 1 - (d : ℝ) ≤ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc A * S ^ (-(d : ℝ)) * (Cn * (2 * S))
      = A * (Cn * 2) * (S ^ (-(d : ℝ)) * S) := by ring
    _ ≤ A * (Cn * 2) * vecEuclideanNorm x ^ (1 - (d : ℝ)) := by
        rw [hSpow]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hxS hd1)
          (mul_nonneg hA (by positivity))

end IsotropicDrift.Foundations.NewtonForms
