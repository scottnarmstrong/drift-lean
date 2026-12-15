/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.UpdateKernel.Pointwise
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Foundations.Gauge.LocalData
import IsotropicDrift.Foundations.NewtonForms.TruncatedSkew
import IsotropicDrift.Foundations.NewtonForms.KernelNorms
import IsotropicDrift.Foundations.CZ.TruncatedNewton
import IsotropicDrift.Foundations.NewtonForms.KernelDuality
import PDEFoundation.Sobolev.W1p.Smooth
import PDEFoundation.Sobolev.W1p.Algebra
import IsotropicDrift.Foundations.NewtonGreen.LocalBounds

/-! # Test-function identities for the compact update kernel -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Convolution

namespace IsotropicDrift.Foundations.UpdateKernel

open PDE NewtonGreen NewtonForms

variable {d : ℕ}

private theorem smooth_scaled {Φ : Vec d → ℝ} (hΦ : Construction.MollifierSpec Φ)
    (S : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Construction.mollifierScaled Φ S) := by
  unfold Construction.mollifierScaled
  exact contDiff_const.mul (hΦ.1.comp (contDiff_id.const_smul S⁻¹))

private theorem integrable_gamma (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S) :
    Integrable (Construction.gammaS kit S) volume := by
  have hs := tsupport_gammaS_subset hd kit hΦ hS
  have hl : LocallyIntegrable (Construction.gammaS kit S) volume := by
    rw [gammaS_eq_truncatedFundamental]
    refine (locallyIntegrable_fundamental hd).sub ?_
    exact (contDiff_fundamentalPotential hd (smooth_scaled hΦ S)
      (hasCompactSupport_mollifierScaled hΦ hS)).continuous.locallyIntegrable
  exact (integrableOn_iff_integrable_of_support_subset ((subset_tsupport _).trans hs)).mp
    (hl.integrableOn_isCompact (isCompact_euclideanClosedBall 0 hS.le))

private theorem integrable_dGamma (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S) (i : Fin d) :
    Integrable (fun x => Construction.dGammaS kit S x i) volume := by
  obtain ⟨C, hC, hb⟩ := exists_dGammaS_norm_le hd kit hΦ
  obtain ⟨_, _, hprofile⟩ := eLpNorm_le_of_newton_profile (d := d) (by omega) (q := 1)
    one_pos (by simp)
  let D := euclideanClosedBall (0 : Vec d) S
  let f : Vec d → ℝ := fun x => Construction.dGammaS kit S x i
  have hD : D ⊆ euclideanBall (0 : Vec d) (2 * S) := by
    intro x hx
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * S)).mpr
      (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mp hx).trans_lt (by linarith))
  have hm : Measurable f := measurable_fderiv_apply_const ℝ _ _
  have hf := hprofile 0 (show 0 < 2 * S by positivity) hC
    (isClosed_euclideanClosedBall _ _).measurableSet hD hm (fun y _ hy => by
      rw [sub_zero]
      exact (abs_apply_le_vecEuclideanNorm _ _).trans (hb hS hy))
  have hs : Function.support f ⊆ D := by
    intro x hx
    by_contra hn
    exact hx (by simp only [f, dGammaS_eq_zero_off_ball hd kit hΦ hS hn, Pi.zero_apply])
  rw [eLpNorm_restrict_eq_of_support_subset hm.aestronglyMeasurable hs, ENNReal.ofReal_one] at hf
  exact memLp_one_iff_integrable.mp (hf.trans_lt ENNReal.ofReal_lt_top)

/-- The classical derivative of `Γ_S` is its weak gradient on the whole space. -/
private theorem integral_gamma_mul_coordDeriv (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (i : Fin d) :
    (∫ w, Construction.gammaS kit S w * euclideanCoordDeriv i ψ w) =
      -∫ w, euclideanCoordDeriv i (Construction.gammaS kit S) w * ψ w := by
  let P : Vec d → ℝ := fundamentalPotential (Construction.mollifierScaled kit.mollifier S)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    contDiff_fundamentalPotential hd (smooth_scaled hΦ S)
      (hasCompactSupport_mollifierScaled hΦ hS)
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
      (fun w => euclideanCoordDeriv i (Construction.gammaS kit S) w * ψ w) :=
    (integrable_dGamma hd kit hΦ hS i).mul_bdd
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
      -(euclideanCoordDeriv i (Construction.gammaS kit S) w * ψ w) -
        euclideanCoordDeriv i P w * ψ w := by
    have : NeZero d := ⟨by omega⟩
    filter_upwards [(countable_singleton (0 : Vec d)).ae_notMem volume] with w hw
    have hw0 : w ≠ 0 := hw
    have hder : euclideanCoordDeriv i (Construction.gammaS kit S) w =
        -newtonKernel w i - euclideanCoordDeriv i P w := by
      rw [gammaS_eq_truncatedFundamental]
      change fderiv ℝ (fundamental - P) w (basisVec i) = _
      rw [fderiv_sub (hasFDerivAt_fundamental hd hw0).differentiableAt
        (hP.differentiable (by simp) w), sub_apply]
      change classicalGradient fundamental w i - _ = _
      rw [classicalGradient_fundamental hd hw0, Pi.neg_apply]
      rfl
    rw [hder]
    ring
  have hsub : (fun w => Construction.gammaS kit S w *
        euclideanCoordDeriv i ψ w) =
      fun w => fundamental w * euclideanCoordDeriv i ψ w - P w * euclideanCoordDeriv i ψ w := by
    funext w
    rw [gammaS_eq_truncatedFundamental]
    exact sub_mul _ _ _
  have h₆ : Integrable (fun w =>
      -(euclideanCoordDeriv i (Construction.gammaS kit S) w * ψ w)) := h₅.neg
  rw [hsub, integral_sub h₁ h₂, hfund, hparts, integral_congr_ae hae,
    integral_sub h₆ h₄, integral_neg]
  ring

private theorem gamma_neg (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) (S : ℝ) (x : Vec d) :
    Construction.gammaS kit S (-x) = Construction.gammaS kit S x := by
  rw [gammaS_eq_truncatedFundamental]
  unfold truncatedFundamental fundamentalPotential
  rw [fundamental_neg, ← integral_neg_eq_self (fun y =>
    fundamental (-x - y) * Construction.mollifierScaled kit.mollifier S y)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change fundamental (-x - -y) * Construction.mollifierScaled kit.mollifier S (-y) =
      fundamental (x - y) * Construction.mollifierScaled kit.mollifier S y
    rw [show -x - -y = -(x - y) by abel, fundamental_neg,
      Construction.mollifierScaled, Construction.mollifierScaled]
    congr 2
    apply hΦ.2.1
    rw [smul_neg, vecEuclideanNorm_neg]

@[expose] noncomputable def updateKernelTest (kit : Construction.Kit d) (S : ℝ) (χ : Vec d → ℝ) (y : Vec d) : ℝ :=
  ∫ w, Construction.gammaS kit S w * χ (w + y)

/-- By evenness of `Γ_S` the adjoint operator is convolution with `Γ_S`. -/
private theorem test_eq_convolution (kit : Construction.Kit d) (hΦ : Construction.MollifierSpec kit.mollifier) (S : ℝ) (χ : Vec d → ℝ) :
    updateKernelTest kit S χ =
      Construction.gammaS kit S ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] χ := by
  funext y
  change (∫ w, Construction.gammaS kit S w * χ (w + y)) =
    ∫ t, Construction.gammaS kit S t * χ (y - t)
  rw [← integral_neg_eq_self (fun t => Construction.gammaS kit S t * χ (y - t))]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change Construction.gammaS kit S w * χ (w + y) =
    Construction.gammaS kit S (-w) * χ (y - -w)
  rw [gamma_neg kit hΦ S, sub_neg_eq_add, add_comm y w]

private theorem compact_gamma (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S) :
    HasCompactSupport (Construction.gammaS kit S) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_euclideanClosedBall 0 hS.le)
    ((subset_tsupport _).trans (tsupport_gammaS_subset hd kit hΦ hS))

/-- The adjoint operator preserves test functions. -/
private theorem contDiff_truncatedNewtonAdjoint (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    ContDiff ℝ (⊤ : ℕ∞) (updateKernelTest kit S χ) := by
  rw [test_eq_convolution kit hΦ]
  exact hχc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_gamma hd kit hΦ hS).locallyIntegrable hχ

/-- The adjoint of a test function has compact support. -/
private theorem hasCompactSupport_truncatedNewtonAdjoint (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S)
    {χ : Vec d → ℝ} (hχc : HasCompactSupport χ) :
    HasCompactSupport (updateKernelTest kit S χ) := by
  rw [test_eq_convolution kit hΦ]
  exact HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ)
    (compact_gamma hd kit hΦ hS) hχc

/-- The adjoint operator commutes with coordinate derivatives. -/
private theorem coordDeriv_truncatedNewtonAdjoint (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (i : Fin d) :
    euclideanCoordDeriv i (updateKernelTest kit S χ) =
      updateKernelTest kit S (euclideanCoordDeriv i χ) := by
  let Γ : Vec d → ℝ := Construction.gammaS kit S
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hΓ : LocallyIntegrable Γ volume := (integrable_gamma hd kit hΦ hS).locallyIntegrable
  rw [test_eq_convolution kit hΦ, test_eq_convolution kit hΦ]
  funext x
  have h := hχc.hasFDerivAt_convolution_right L hΓ (hχ.of_le (by simp)) x
  unfold euclideanCoordDeriv
  rw [h.fderiv]
  have hex : ConvolutionExistsAt Γ (fderiv ℝ χ) x (L.precompR (Vec d)) volume :=
    (hχc.fderiv ℝ).convolutionExists_right (L.precompR (Vec d)) hΓ
      (hχ.continuous_fderiv (by simp)) x
  change (∫ t, (L.precompR (Vec d)) (Γ t) (fderiv ℝ χ (x - t))) (basisVec i) =
    ∫ t, Γ t * fderiv ℝ χ (x - t) (basisVec i)
  rw [ContinuousLinearMap.integral_apply hex]
  rfl

/-- Pairing `∂ₖΓ_S(· - y)` with a test function is minus the adjoint applied to
its `k`th derivative. -/
private theorem integral_coordDeriv_truncatedNewton_sub_mul (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (k : Fin d)
    (y : Vec d) :
    (∫ x, euclideanCoordDeriv k (Construction.gammaS kit S) (x - y) * χ x) =
      -updateKernelTest kit S (euclideanCoordDeriv k χ) y := by
  let f : Vec d → ℝ := fun w => χ (w + y)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hχ.comp (contDiff_id.add contDiff_const)
  have hfc : HasCompactSupport f := hχc.comp_homeomorph (Homeomorph.addRight y)
  have hder (w : Vec d) : euclideanCoordDeriv k f w = euclideanCoordDeriv k χ (w + y) := by
    unfold euclideanCoordDeriv
    rw [fderiv_comp_add_right]
  have h := integral_gamma_mul_coordDeriv hd kit hΦ hS hf hfc k
  simp only [hder] at h
  rw [show updateKernelTest kit S (euclideanCoordDeriv k χ) y =
      -∫ w, euclideanCoordDeriv k (Construction.gammaS kit S) w * f w from h,
    neg_neg, ← integral_add_right_eq_self (fun x =>
      euclideanCoordDeriv k (Construction.gammaS kit S) (x - y) * χ x) y]
  simp only [add_sub_cancel_right, f]

private theorem truncatedNewtonAdjoint_laplacian (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (y : Vec d) :
    updateKernelTest kit S (euclideanCoordLaplacian ψ) y =
      -ψ y + ∫ x, Construction.mollifierScaled kit.mollifier S (x - y) * ψ x := by
  let f := fun w : Vec d => ψ (w + y)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hψ.comp (contDiff_id.add contDiff_const)
  have hfc : HasCompactSupport f := hψc.comp_homeomorph (Homeomorph.addRight y)
  have hder (w : Vec d) : euclideanCoordLaplacian f w = euclideanCoordLaplacian ψ (w + y) := by
    unfold euclideanCoordLaplacian euclideanCoordSecondDeriv
    congr 1
    funext i
    unfold euclideanCoordDeriv f
    simp_rw [fderiv_comp_add_right]
    exact congrArg (fun D : Vec d →L[ℝ] ℝ => D (basisVec i))
      (fderiv_comp_add_right (f := fun x => fderiv ℝ ψ x (basisVec i)) (x := w) y)
  have h := integral_gammaS_neg_laplacian hd kit hΦ hS hf hfc
  simp_rw [hder, mul_neg, integral_neg] at h
  change -(updateKernelTest kit S (euclideanCoordLaplacian ψ) y) =
    ψ (0 + y) - ∫ w, Construction.mollifierScaled kit.mollifier S w * ψ (w + y) at h
  rw [zero_add, ← integral_add_right_eq_self
    (fun x => Construction.mollifierScaled kit.mollifier S (x - y) * ψ x) y] at *
  simp only [add_sub_cancel_right] at *
  linarith only [h]

local notation "skewEntry(" K "," S "," J "," x "," i "," j ")" =>
  ((∫ y, Construction.dGammaS K S (x - y) j * J y i) -
    ∫ y, Construction.dGammaS K S (x - y) i * J y j)

/-- Section 11. Column divergence tested against a compactly
supported smooth function. The final term pairs the distributional divergence
of J against the adjoint of the derivative kernel. -/
theorem integral_updateSkew_column (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S)
    {J : Vec d → Vec d} (hJ : ∀ i, LocallyIntegrable (fun x => J x i) volume)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (j : Fin d) :
    (∫ x, ∑ i, skewEntry(kit, S, J, x, i, j) * euclideanCoordDeriv i ψ x) =
      -(∫ x, J x j * ψ x) +
      (∫ x, (∫ y, Construction.mollifierScaled kit.mollifier S (x - y) * J y j) * ψ x) -
      ∫ y, vecDot (J y) (classicalGradient
        (updateKernelTest kit S (euclideanCoordDeriv j ψ)) y) := by
  let K : Fin d → Vec d → ℝ := fun k =>
    euclideanCoordDeriv k (Construction.gammaS kit S)
  have hK (k : Fin d) : Integrable (K k) volume := integrable_dGamma hd kit hΦ hS k
  have hKs (k : Fin d) : ∀ z ∉ euclideanClosedBall (0 : Vec d) S, K k z = 0 :=
    fun z hz => by
      change Construction.dGammaS kit S z k = 0
      rw [dGammaS_eq_zero_off_ball hd kit hΦ hS hz, Pi.zero_apply]
  have hD (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i ψ) :=
    contDiff_euclideanCoordDeriv hψ i
  have hDc (i : Fin d) : HasCompactSupport (euclideanCoordDeriv i ψ) :=
    hasCompactSupport_euclideanCoordDeriv hψc i
  have hpair (k i : Fin d) (F : Vec d → ℝ) (hF : LocallyIntegrable F volume) :
      (∫ x, (∫ y, K k (x - y) * F y) * euclideanCoordDeriv i ψ x) =
        -∫ y, F y * updateKernelTest kit S
          (euclideanCoordDeriv k (euclideanCoordDeriv i ψ)) y := by
    rw [integral_kernel_convolution_mul (hK k) (hKs k) hF (hD i).continuous (hDc i),
      ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change F y * (∫ x, K k (x - y) * euclideanCoordDeriv i ψ x) = _
    rw [show (∫ x, K k (x - y) * euclideanCoordDeriv i ψ x) =
      -updateKernelTest kit S (euclideanCoordDeriv k (euclideanCoordDeriv i ψ)) y from
      integral_coordDeriv_truncatedNewton_sub_mul hd kit hΦ hS (hD i) (hDc i) k y, mul_neg]
  let χ : Vec d → ℝ := updateKernelTest kit S (euclideanCoordDeriv j ψ)
  -- the mixed adjoint terms are derivatives of one test function
  have hmix (i : Fin d) :
      updateKernelTest kit S (euclideanCoordDeriv j (euclideanCoordDeriv i ψ)) =
        euclideanCoordDeriv i χ := by
    rw [coordDeriv_truncatedNewtonAdjoint hd kit hΦ hS (hD j) (hDc j) i]
    exact congrArg _ (euclideanCoordSecondDeriv_comm_fun hψ i j)
  have hDD (i k : Fin d) :
      ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv k (euclideanCoordDeriv i ψ)) :=
    contDiff_euclideanCoordDeriv (hD i) k
  have hDDc (i k : Fin d) :
      HasCompactSupport (euclideanCoordDeriv k (euclideanCoordDeriv i ψ)) :=
    hasCompactSupport_euclideanCoordDeriv (hDc i) k
  have hAint (i k l : Fin d) : Integrable (fun y => J y l * updateKernelTest kit S
      (euclideanCoordDeriv k (euclideanCoordDeriv i ψ)) y) volume :=
    (hJ l).integrable_smul_right_of_hasCompactSupport
      (contDiff_truncatedNewtonAdjoint hd kit hΦ hS (hDD i k) (hDDc i k)).continuous
      (hasCompactSupport_truncatedNewtonAdjoint hd kit hΦ hS (hDDc i k))
  have hfirst : (∑ i, ∫ y, J y i * updateKernelTest kit S
        (euclideanCoordDeriv j (euclideanCoordDeriv i ψ)) y) = ∫ y, vecDot (J y) (classicalGradient χ y) := by
    rw [← integral_finsetSum _ fun i _ => hAint i j i]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmix]
    rfl
  have hsecond : (∑ i, ∫ y, J y j * updateKernelTest kit S
        (euclideanCoordDeriv i (euclideanCoordDeriv i ψ)) y) =
      -(∫ y, J y j * ψ y) + ∫ x, (∫ y, Construction.mollifierScaled kit.mollifier S (x - y) * J y j) * ψ x := by
    have hlap (y : Vec d) : (∑ i, J y j * updateKernelTest kit S
          (euclideanCoordDeriv i (euclideanCoordDeriv i ψ)) y) =
        J y j * updateKernelTest kit S (euclideanCoordLaplacian ψ) y := by
      rw [← Finset.mul_sum]
      congr 1
      have hint (i : Fin d) : Integrable (fun w => Construction.gammaS kit S w *
          euclideanCoordDeriv i (euclideanCoordDeriv i ψ) (w + y)) volume :=
        (integrable_gamma hd kit hΦ hS).mul_bdd
          (c := ((hDDc i i).exists_bound_of_continuous (hDD i i).continuous).choose)
          ((hDD i i).continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
          (Eventually.of_forall fun w =>
            ((hDDc i i).exists_bound_of_continuous (hDD i i).continuous).choose_spec (w + y))
      unfold updateKernelTest
      rw [← integral_finsetSum _ fun i _ => hint i]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      change (∑ i, Construction.gammaS kit S w *
          euclideanCoordDeriv i (euclideanCoordDeriv i ψ) (w + y)) =
        Construction.gammaS kit S w * euclideanCoordLaplacian ψ (w + y)
      rw [← Finset.mul_sum]
      rfl
    have hmol : Integrable (Construction.mollifierScaled kit.mollifier S) volume :=
      (smooth_scaled hΦ S).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_mollifierScaled hΦ hS)
    have hmols : ∀ z ∉ euclideanClosedBall (0 : Vec d) S, Construction.mollifierScaled kit.mollifier S z = 0 := by
      intro z hz
      rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero, not_le] at hz
      exact mollifierScaled_eq_zero hΦ hS hz.le
    have hJψ : Integrable (fun y => J y j * ψ y) volume :=
      (hJ j).integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
    have hF := integral_kernel_convolution_mul hmol hmols (hJ j) hψ.continuous hψc
    have hFi : Integrable (fun y => J y j * ∫ x, Construction.mollifierScaled kit.mollifier S (x - y) * ψ x) volume := by
      have h :=
        (integrable_kernel_data_test hmol hmols (hJ j) hψ.continuous hψc).integral_prod_right
      refine h.congr (Eventually.of_forall fun y => ?_)
      change (∫ x, Construction.mollifierScaled kit.mollifier S (x - y) * J y j * ψ x) =
        J y j * ∫ x, Construction.mollifierScaled kit.mollifier S (x - y) * ψ x
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have hJψn : Integrable (fun y => -(J y j * ψ y)) volume := hJψ.neg
    rw [← integral_finsetSum _ fun i _ => hAint i i j, hF, ← integral_neg,
      ← integral_add hJψn hFi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (∑ i, J y j * updateKernelTest kit S
        (euclideanCoordDeriv i (euclideanCoordDeriv i ψ)) y) =
      -(J y j * ψ y) + J y j * ∫ x, Construction.mollifierScaled kit.mollifier S (x - y) * ψ x
    rw [hlap, truncatedNewtonAdjoint_laplacian hd kit hΦ hS hψ hψc]
    ring
  have hI (k i : Fin d) (F : Vec d → ℝ) (hF : LocallyIntegrable F volume) :
      Integrable (fun x => (∫ y, K k (x - y) * F y) * euclideanCoordDeriv i ψ x) volume :=
    integrable_kernel_convolution_mul (hK k) (hKs k) hF (hD i).continuous (hDc i)
  have hLHS : (∫ x, ∑ i, skewEntry(kit, S, J, x, i, j) * euclideanCoordDeriv i ψ x) =
      ∑ i, ((∫ x, (∫ y, K j (x - y) * J y i) * euclideanCoordDeriv i ψ x) -
        ∫ x, (∫ y, K i (x - y) * J y j) * euclideanCoordDeriv i ψ x) := by
    have hterm (i : Fin d) : Integrable (fun x =>
        skewEntry(kit, S, J, x, i, j) * euclideanCoordDeriv i ψ x) volume := by
      refine ((hI j i _ (hJ i)).sub (hI i i _ (hJ j))).congr (Eventually.of_forall fun x => ?_)
      exact (sub_mul _ _ _).symm
    rw [integral_finsetSum _ fun i _ => hterm i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_sub (hI j i _ (hJ i)) (hI i i _ (hJ j))]
    exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
  rw [hLHS, Finset.sum_sub_distrib]
  simp_rw [fun i => hpair j i _ (hJ i), fun i => hpair i i _ (hJ j)]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, hfirst, hsecond]
  ring

/-- Section 11. When the divergence is represented by a
locally integrable function, the distributional term is the ordinary convolution. -/
theorem integral_updateSkew_column_of_div (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S)
    {J : Vec d → Vec d} {g : Vec d → ℝ} (hJ : ∀ i, LocallyIntegrable (fun x => J x i) volume)
    (hg : LocallyIntegrable g volume)
    (hdiv : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      (∫ y, vecDot (J y) (classicalGradient χ y)) = -(∫ y, g y * χ y))
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (j : Fin d) :
    (∫ x, ∑ i, skewEntry(kit, S, J, x, i, j) * euclideanCoordDeriv i ψ x) =
      -(∫ x, (J x j - (∫ y, Construction.mollifierScaled kit.mollifier S (x - y) * J y j) +
        ∫ y, Construction.dGammaS kit S (x - y) j * g y) * ψ x) := by
  let K : Vec d → ℝ := fun x => Construction.dGammaS kit S x j
  let Φ := Construction.mollifierScaled kit.mollifier S
  let χ := updateKernelTest kit S (euclideanCoordDeriv j ψ)
  have hK := integrable_dGamma hd kit hΦ hS j
  have hKs (x : Vec d) (hx : x ∉ euclideanClosedBall 0 S) : K x = 0 := by
    change Construction.dGammaS kit S x j = 0
    rw [dGammaS_eq_zero_off_ball hd kit hΦ hS hx, Pi.zero_apply]
  have hΦi : Integrable Φ volume :=
    (smooth_scaled hΦ S).continuous.integrable_of_hasCompactSupport (hasCompactSupport_mollifierScaled hΦ hS)
  have hΦs (x : Vec d) (hx : x ∉ euclideanClosedBall 0 S) : Φ x = 0 := by
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero, not_le] at hx
    exact mollifierScaled_eq_zero hΦ hS hx.le
  have hχ := contDiff_truncatedNewtonAdjoint hd kit hΦ hS
    (contDiff_euclideanCoordDeriv hψ j) (hasCompactSupport_euclideanCoordDeriv hψc j)
  have hχc := hasCompactSupport_truncatedNewtonAdjoint hd kit hΦ hS
    (hasCompactSupport_euclideanCoordDeriv hψc j)
  have hconv : (∫ x, (∫ y, K (x - y) * g y) * ψ x) = -(∫ y, g y * χ y) := by
    rw [integral_kernel_convolution_mul hK hKs hg hψ.continuous hψc, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h := integral_coordDeriv_truncatedNewton_sub_mul hd kit hΦ hS hψ hψc j y
    change (∫ x, K (x - y) * ψ x) = -χ y at h
    change g y * (∫ x, K (x - y) * ψ x) = -(g y * χ y)
    rw [h, mul_neg]
  have hJψ : Integrable (fun x => J x j * ψ x) volume := (hJ j).integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
  have hΦψ := integrable_kernel_convolution_mul hΦi hΦs (hJ j) hψ.continuous hψc
  have hKψ : Integrable (fun x => (∫ y, K (x - y) * g y) * ψ x) volume :=
    integrable_kernel_convolution_mul hK hKs hg hψ.continuous hψc
  rw [integral_updateSkew_column hd kit hΦ hS hJ hψ hψc j]
  change -(∫ x, J x j * ψ x) + (∫ x, (∫ y, Φ (x - y) * J y j) * ψ x) -
    (∫ y, vecDot (J y) (classicalGradient χ y)) =
    -(∫ x, (J x j - (∫ y, Φ (x - y) * J y j) + ∫ y, K (x - y) * g y) * ψ x)
  rw [hdiv χ hχ hχc]
  have he : (fun x => (J x j - (∫ y, Φ (x - y) * J y j) +
        ∫ y, K (x - y) * g y) * ψ x) =
      ((fun x => J x j * ψ x) - (fun x => (∫ y, Φ (x - y) * J y j) * ψ x)) +
        (fun x => (∫ y, K (x - y) * g y) * ψ x) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul]
  let f₁ : Vec d → ℝ := fun x => J x j * ψ x
  let f₂ : Vec d → ℝ := fun x => (∫ y, Φ (x - y) * J y j) * ψ x
  let f₃ : Vec d → ℝ := fun x => (∫ y, K (x - y) * g y) * ψ x
  have hadd : integral volume ((f₁ - f₂) + f₃) =
      integral volume (f₁ - f₂) + integral volume f₃ := integral_add (hJψ.sub hΦψ) hKψ
  have hsub : integral volume (f₁ - f₂) = integral volume f₁ - integral volume f₂ :=
    integral_sub hJψ hΦψ
  rw [he, hadd, hsub]
  dsimp only [f₁, f₂, f₃]
  rw [hconv]
  ring

/-- Section 11, specialized to the existing field from d.update. -/
theorem integral_jjNu_column (hd : 3 ≤ d) (p : Construction.ConstructionParams d)
    (kit : Construction.Kit d) (hΦ : Construction.MollifierSpec kit.mollifier)
    (dat : Construction.UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
    (st : Construction.State d) (ω : Construction.Realization d) (ν : ℕ)
    (hS : 0 < Construction.substepScale p n (ν + 1))
    (hJ : ∀ i, LocallyIntegrable
      (fun x => Construction.jNu p kit dat n σ Pm st ω ν x i) volume)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (j : Fin d) :
    let S := Construction.substepScale p n (ν + 1)
    let J := Construction.jNu p kit dat n σ Pm st ω ν
    (∫ x, ∑ i, Construction.jjNu p kit dat n σ Pm st ω ν x i j * euclideanCoordDeriv i ψ x) =
      -(∫ x, J x j * ψ x) +
      (∫ x, (∫ y, Construction.mollifierScaled kit.mollifier S (x - y) * J y j) * ψ x) -
      ∫ y, vecDot (J y) (classicalGradient
        (updateKernelTest kit S (euclideanCoordDeriv j ψ)) y) := by
  exact integral_updateSkew_column hd kit hΦ hS hJ hψ hψc j

private theorem differentiableAt_gamma (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S)
    {x : Vec d} (hx : x ≠ 0) : DifferentiableAt ℝ (Construction.gammaS kit S) x := by
  rw [gammaS_eq_truncatedFundamental]
  exact (hasFDerivAt_fundamental hd hx).differentiableAt.sub
    ((contDiff_fundamentalPotential hd (smooth_scaled hΦ S)
      (hasCompactSupport_mollifierScaled hΦ hS)).differentiable (by simp) x)

private theorem kernel_product_integrable {S p q : ℝ} (hS : 0 < S)
    {K F : Vec d → ℝ} (hK : MemLp K (ENNReal.ofReal q) volume)
    (hs : ∀ z ∉ euclideanClosedBall 0 S, K z = 0)
    [ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1]
    (x : Vec d) (hF : MemLp F (ENNReal.ofReal p) (volumeOn (euclideanClosedBall x S))) :
    Integrable (fun y => K (x - y) * F y) volume := by
  have hkx := (hK.comp_measurePreserving (volume.measurePreserving_sub_left x)).mono_measure
    (Measure.restrict_le_self (s := euclideanClosedBall x S))
  refine (integrableOn_iff_integrable_of_support_subset (s := euclideanClosedBall x S) ?_).mp
    (hkx.integrable_mul hF)
  intro y hy
  by_contra hn
  have hn' : x - y ∉ euclideanClosedBall 0 S := by
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero, vecEuclideanNorm_sub_comm]
    exact fun h => hn ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mpr h)
  apply hy
  change K (x - y) * F y = 0
  rw [hs _ hn', zero_mul]

/-- Section 11. The skew field belongs entrywise to
`W^{1,2d}` on every ball by Calderón–Zygmund and a smooth compact correction. -/
theorem memW1p_updateSkew_on_ball (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S)
    {J : Vec d → Vec d} (hJ : ∀ i, MemLpLocOn univ (2 * d : ℕ) (fun x => J x i))
    (z : Vec d) {R : ℝ} (hR : 0 < R) (i j : Fin d) :
    MemW1p (euclideanBall z R) (2 * d : ℕ) (fun x => skewEntry(kit, S, J, x, i, j)) := by
  let p : ℝ := 2 * d
  let q : ℝ := p / (p - 1)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 2 ≤ p := by dsimp [p]; linarith
  have hpq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent (by linarith)
  let : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 := hpq.symm.ennrealOfReal
  have hcast : ENNReal.ofReal p = (2 * d : ℕ) := by
    dsimp [p]
    exact_mod_cast ENNReal.ofReal_natCast (2 * d)
  rw [← hcast] at hJ ⊢
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
  have hl (k : Fin d) : LocallyIntegrable (fun x => J x k) volume :=
    locallyIntegrableOn_univ.mp ((hJ k).locallyIntegrableOn isOpen_univ hp1)
  have hball (k : Fin d) : MemLp (fun x => J x k) (ENNReal.ofReal p)
      (volumeOn (euclideanBall z (R + S))) := by
    apply (hJ k _ (isCompact_euclideanClosedBall z (by positivity : 0 ≤ R + S)) (subset_univ _)).mono_measure
    apply Measure.restrict_mono_set
    intro x hx
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity : 0 ≤ R + S)).mpr
      ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < R + S)).mp hx).le
  have hballV : MemLp (fun x => vecEuclideanNorm (J x)) (ENNReal.ofReal p)
      (volumeOn (euclideanBall z (R + S))) :=
    (memLp_finsetSum' (Finset.univ : Finset (Fin d)) (fun k _ => (hball k).abs)).mono'
      (aestronglyMeasurable_vecEuclideanNorm_of_coord (fun k => (hball k).aestronglyMeasurable))
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
        simpa only [Finset.sum_apply, Pi.abs_apply] using vecEuclideanNorm_le_sum_abs (J x))
  obtain ⟨_, _, hCZ⟩ := exists_truncatedSkewPotential_gradient_bound d hd
  obtain ⟨u, hu⟩ := (hCZ hS hR hp z i j (fun k => (hball k).aestronglyMeasurable) hballV).1
  let Γ := truncatedFundamental (radialMollifier (d := d) S)
  let D := Construction.gammaS kit S - Γ
  have hD : ContDiff ℝ (⊤ : ℕ∞) D := by
    unfold D Γ
    rw [gammaS_eq_truncatedFundamental]
    have he : truncatedFundamental (Construction.mollifierScaled kit.mollifier S) -
        truncatedFundamental (radialMollifier S) =
        fundamentalPotential (radialMollifier S) -
        fundamentalPotential (Construction.mollifierScaled kit.mollifier S) := by
      funext x
      simp only [Pi.sub_apply, truncatedFundamental]
      ring
    rw [he]
    exact (contDiff_fundamentalPotential hd (contDiff_radialMollifier d S)
      (hasCompactSupport_radialMollifier d hS)).sub
      (contDiff_fundamentalPotential hd (smooth_scaled hΦ S) (hasCompactSupport_mollifierScaled hΦ hS))
  have hDc : HasCompactSupport D := by
    apply (compact_gamma hd kit hΦ hS).sub
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_euclideanClosedBall 0 hS.le)
    exact (subset_tsupport _).trans (tsupport_truncatedFundamental_subset hd
      (contDiff_radialMollifierProfile d S).continuous hS
      (fun _ ht => radialMollifierProfile_eq_zero d hS ht) (integral_radialMollifier d hS))
  let C (k l : Fin d) (x : Vec d) := ∫ y, euclideanCoordDeriv k D (x - y) * J y l
  have hC (k l : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (C k l) := by
    have he : C k l = euclideanCoordDeriv k D ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (fun x => J x l) := by
      funext x
      change _ = ∫ t, euclideanCoordDeriv k D t * J (x - t) l
      rw [← integral_sub_left_eq_self
        (fun t => euclideanCoordDeriv k D t * J (x - t) l) volume x]
      simp only [sub_sub_cancel, C]
    rw [he]
    exact (hasCompactSupport_euclideanCoordDeriv hDc k).contDiff_convolution_left
      (ContinuousLinearMap.mul ℝ ℝ) (contDiff_euclideanCoordDeriv hD k) (hl l)
  let v := W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain (p := ENNReal.ofReal p)
    (isOpenBoundedConvexDomain_euclideanBall z hR)
    ((hC j i).sub (hC i j) |>.of_le (by simp))
  refine ⟨u + v, ?_⟩
  rw [W1pFunction.add_toFun, hu, W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain_toFun]
  have hq : 0 < q := hpq.symm.pos
  have hqsub : ((d : ℝ) - 1) * q < d := by
    dsimp [q, p]
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < (2 * d - 1 : ℝ))]
    linarith only [show (0 : ℝ) < d by linarith]
  obtain ⟨_, _, hA⟩ := eLpNorm_truncatedFundamental_radialMollifier_deriv_le (d := d) hd hq hqsub
  have hK (k : Fin d) : MemLp (euclideanCoordDeriv k Γ) (ENNReal.ofReal q) volume := by
    exact (hA hS k).trans_lt ENNReal.ofReal_lt_top
  have hconv (k l : Fin d) (x : Vec d) :
      (∫ y, Construction.dGammaS kit S (x - y) k * J y l) =
        (∫ y, euclideanCoordDeriv k Γ (x - y) * J y l) + C k l x := by
    have h1 := kernel_product_integrable hS (hK k)
      (fun _ hx => CZ.truncated_newton_gradient_eq_zero_off_ball hd hS k hx) x
      (hJ l _ (isCompact_euclideanClosedBall x hS.le) (subset_univ _))
    have h2 : Integrable (fun y => euclideanCoordDeriv k D (x - y) * J y l) volume := by
      have hct : Continuous (fun y => euclideanCoordDeriv k D (x - y)) :=
        (contDiff_euclideanCoordDeriv hD k).continuous.comp
          (continuous_const.sub continuous_id)
      have hctc := (hasCompactSupport_euclideanCoordDeriv hDc k).comp_homeomorph
        (Homeomorph.subLeft x)
      exact ((hl l).integrable_smul_right_of_hasCompactSupport hct hctc).congr
        (Eventually.of_forall fun y => mul_comm _ _)
    change _ = _ + ∫ y, euclideanCoordDeriv k D (x - y) * J y l
    rw [← integral_add h1 h2]
    apply integral_congr_ae
    let : NeZero d := ⟨by omega⟩
    filter_upwards [(countable_singleton x).ae_notMem (volume : Measure (Vec d))] with y hy
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    have hΓ : DifferentiableAt ℝ Γ (x - y) :=
      (hasFDerivAt_fundamental hd hxy).differentiableAt.sub
        ((contDiff_fundamentalPotential hd (contDiff_radialMollifier d S)
          (hasCompactSupport_radialMollifier d hS)).differentiable (by simp) _)
    unfold euclideanCoordDeriv D Construction.dGammaS
    rw [fderiv_sub (differentiableAt_gamma hd kit hΦ hS hxy) hΓ, sub_apply]
    ring
  funext x
  simp only [truncatedSkewPotential]
  rw [hconv j i, hconv i j]
  change _ = _ + _
  ring

end IsotropicDrift.Foundations.UpdateKernel

end
