/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
import IsotropicDrift.Foundations.NewtonForms.TruncatedKernel

/-! # Duality for convolution with the truncated Newton kernels

Fubini for convolution against a compactly supported integrable kernel with
locally integrable data, and the adjoint operator
`T_S χ (y) = ∫ Γ_S(w) χ(w + y) dw` of convolution with the truncated Newton
kernel on test functions. These are the tools behind the column divergence
identity of the skew potential in Section 11.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Convolution

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

/-- Joint integrability of `K(x - y) F(y) φ(x)` for a kernel supported in a ball,
locally integrable data and a continuous compactly supported test function. -/
theorem integrable_kernel_data_test {K F φ : Vec d → ℝ} {S : ℝ}
    (hK : Integrable K volume) (hKs : ∀ z ∉ euclideanClosedBall (0 : Vec d) S, K z = 0)
    (hF : LocallyIntegrable F volume) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun q : Vec d × Vec d => K (q.1 - q.2) * F q.2 * φ q.1)
      (volume.prod volume) := by
  have hBc : IsCompact (euclideanClosedBall (0 : Vec d) S) := by
    by_cases hS : 0 ≤ S
    · exact isCompact_euclideanClosedBall 0 hS
    have h : euclideanClosedBall (0 : Vec d) S = euclideanClosedBall 0 (-S) := by
      ext z
      change vecNormSq (z - 0) ≤ S ^ 2 ↔ vecNormSq (z - 0) ≤ (-S) ^ 2
      rw [neg_sq]
    rw [h]
    exact isCompact_euclideanClosedBall 0 (by linarith)
  let A : Set (Vec d) := (fun q : Vec d × Vec d => q.1 - q.2) ''
    (tsupport φ ×ˢ euclideanClosedBall (0 : Vec d) S)
  have hA : IsCompact A :=
    (hφc.isCompact.prod hBc).image (continuous_fst.sub continuous_snd)
  have hF' : Integrable (A.indicator F) volume :=
    (integrable_indicator_iff hA.measurableSet).mpr (hF.integrableOn_isCompact hA)
  have h := hF'.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hK
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ
  have h' := h.mul_bdd (c := M) (g := fun q : Vec d × Vec d => φ q.1)
    (hφ.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun q => hM q.1)
  refine h'.congr (Eventually.of_forall fun q => ?_)
  change A.indicator F q.2 * K (q.1 - q.2) * φ q.1 = K (q.1 - q.2) * F q.2 * φ q.1
  by_cases hq : K (q.1 - q.2) * φ q.1 = 0
  · rcases mul_eq_zero.mp hq with h0 | h0 <;> simp [h0]
  have hmem : q.2 ∈ A := by
    refine ⟨(q.1, q.1 - q.2), ⟨subset_tsupport _ (right_ne_zero_of_mul hq), ?_⟩, ?_⟩
    · by_contra hn
      exact left_ne_zero_of_mul hq (hKs _ hn)
    · exact sub_sub_cancel q.1 q.2
  rw [indicator_of_mem hmem, mul_comm (F q.2)]

/-- The product of a kernel convolution with a test function is integrable. -/
theorem integrable_kernel_convolution_mul {K F φ : Vec d → ℝ} {S : ℝ}
    (hK : Integrable K volume) (hKs : ∀ z ∉ euclideanClosedBall (0 : Vec d) S, K z = 0)
    (hF : LocallyIntegrable F volume) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x => (∫ y, K (x - y) * F y) * φ x) volume := by
  have h := (integrable_kernel_data_test hK hKs hF hφ hφc).integral_prod_left
  refine h.congr (Eventually.of_forall fun x => ?_)
  exact integral_mul_const (φ x) fun y => K (x - y) * F y

/-- Fubini for a kernel convolution paired with a test function. -/
theorem integral_kernel_convolution_mul {K F φ : Vec d → ℝ} {S : ℝ}
    (hK : Integrable K volume) (hKs : ∀ z ∉ euclideanClosedBall (0 : Vec d) S, K z = 0)
    (hF : LocallyIntegrable F volume) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (∫ x, (∫ y, K (x - y) * F y) * φ x) = ∫ y, F y * ∫ x, K (x - y) * φ x := by
  have h := integrable_kernel_data_test hK hKs hF hφ hφc
  calc (∫ x, (∫ y, K (x - y) * F y) * φ x)
      = ∫ x, ∫ y, K (x - y) * F y * φ x :=
        integral_congr_ae (Eventually.of_forall fun x =>
          (integral_mul_const (φ x) fun y => K (x - y) * F y).symm)
    _ = ∫ y, ∫ x, K (x - y) * F y * φ x := integral_integral_swap h
    _ = ∫ y, F y * ∫ x, K (x - y) * φ x := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change (∫ x, K (x - y) * F y * φ x) = F y * ∫ x, K (x - y) * φ x
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- The adjoint of convolution with `Γ_S` on test functions. -/
@[expose] noncomputable def truncatedNewtonAdjoint (S : ℝ) (χ : Vec d → ℝ) (y : Vec d) : ℝ :=
  ∫ w, truncatedFundamental (radialMollifier S) w * χ (w + y)

/-- By evenness of `Γ_S` the adjoint operator is convolution with `Γ_S`. -/
theorem truncatedNewtonAdjoint_eq_convolution (S : ℝ) (χ : Vec d → ℝ) :
    truncatedNewtonAdjoint S χ =
      truncatedFundamental (radialMollifier S) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] χ := by
  funext y
  change (∫ w, truncatedFundamental (radialMollifier S) w * χ (w + y)) =
    ∫ t, truncatedFundamental (radialMollifier S) t * χ (y - t)
  rw [← integral_neg_eq_self (fun t => truncatedFundamental (radialMollifier S) t * χ (y - t))]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change truncatedFundamental (radialMollifier S) w * χ (w + y) =
    truncatedFundamental (radialMollifier S) (-w) * χ (y - -w)
  rw [truncatedFundamental_radialMollifier_neg, sub_neg_eq_add, add_comm y w]

private theorem hasCompactSupport_truncatedNewton (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S) :
    HasCompactSupport (truncatedFundamental (radialMollifier (d := d) S)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_euclideanClosedBall 0 hS.le)
    ((subset_tsupport _).trans (tsupport_truncatedFundamental_subset hd
      (contDiff_radialMollifierProfile d S).continuous hS
      (fun _ ht => radialMollifierProfile_eq_zero d hS ht) (integral_radialMollifier d hS)))

/-- The adjoint operator preserves test functions. -/
theorem contDiff_truncatedNewtonAdjoint (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    ContDiff ℝ (⊤ : ℕ∞) (truncatedNewtonAdjoint S χ) := by
  rw [truncatedNewtonAdjoint_eq_convolution]
  exact hχc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_truncatedNewton hd hS).locallyIntegrable hχ

/-- The adjoint of a test function has compact support. -/
theorem hasCompactSupport_truncatedNewtonAdjoint (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    {χ : Vec d → ℝ} (hχc : HasCompactSupport χ) :
    HasCompactSupport (truncatedNewtonAdjoint S χ) := by
  rw [truncatedNewtonAdjoint_eq_convolution]
  exact HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ)
    (hasCompactSupport_truncatedNewton hd hS) hχc

/-- The adjoint operator commutes with coordinate derivatives. -/
theorem coordDeriv_truncatedNewtonAdjoint (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (i : Fin d) :
    euclideanCoordDeriv i (truncatedNewtonAdjoint S χ) =
      truncatedNewtonAdjoint S (euclideanCoordDeriv i χ) := by
  let Γ : Vec d → ℝ := truncatedFundamental (radialMollifier S)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hΓ : LocallyIntegrable Γ volume := (integrable_truncatedNewton hd hS).locallyIntegrable
  rw [truncatedNewtonAdjoint_eq_convolution, truncatedNewtonAdjoint_eq_convolution]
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
theorem integral_coordDeriv_truncatedNewton_sub_mul (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (k : Fin d)
    (y : Vec d) :
    (∫ x, euclideanCoordDeriv k (truncatedFundamental (radialMollifier S)) (x - y) * χ x) =
      -truncatedNewtonAdjoint S (euclideanCoordDeriv k χ) y := by
  let f : Vec d → ℝ := fun w => χ (w + y)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hχ.comp (contDiff_id.add contDiff_const)
  have hfc : HasCompactSupport f := hχc.comp_homeomorph (Homeomorph.addRight y)
  have hder (w : Vec d) : euclideanCoordDeriv k f w = euclideanCoordDeriv k χ (w + y) := by
    unfold euclideanCoordDeriv
    rw [fderiv_comp_add_right]
  have h := integral_truncatedNewton_mul_coordDeriv hd hS hf hfc k
  simp only [hder] at h
  rw [show truncatedNewtonAdjoint S (euclideanCoordDeriv k χ) y =
      -∫ w, euclideanCoordDeriv k (truncatedFundamental (radialMollifier S)) w * f w from h,
    neg_neg, ← integral_add_right_eq_self (fun x =>
      euclideanCoordDeriv k (truncatedFundamental (radialMollifier S)) (x - y) * χ x) y]
  simp only [add_sub_cancel_right, f]

/-- The adjoint applied to a Laplacian: `T_S(Δψ) = -ψ + Φ_S ⋆ ψ`. -/
theorem truncatedNewtonAdjoint_laplacian (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (y : Vec d) :
    truncatedNewtonAdjoint S (euclideanCoordLaplacian ψ) y =
      -ψ y + ∫ x, radialMollifier S (x - y) * ψ x := by
  have h := integral_truncatedNewton_neg_laplacian_at hd hS hψ hψc y
  have h' : (∫ x, truncatedFundamental (radialMollifier S) (x - y) *
        (-euclideanCoordLaplacian ψ x)) =
      -truncatedNewtonAdjoint S (euclideanCoordLaplacian ψ) y := by
    rw [← integral_add_right_eq_self (fun x =>
      truncatedFundamental (radialMollifier S) (x - y) * (-euclideanCoordLaplacian ψ x)) y]
    unfold truncatedNewtonAdjoint
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change truncatedFundamental (radialMollifier S) (w + y - y) *
        (-euclideanCoordLaplacian ψ (w + y)) =
      -(truncatedFundamental (radialMollifier S) w * euclideanCoordLaplacian ψ (w + y))
    rw [add_sub_cancel_right, mul_neg]
  rw [h'] at h
  linarith only [h]

end IsotropicDrift.Foundations.NewtonForms
