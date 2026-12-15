/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.GraphPairing
public import PDEFoundation.Sobolev.H1.Smooth
import PDEFoundation.Sobolev.H1.CoefficientGradientAction
public import PDEFoundation.Sobolev.Inequalities.ConvexPoincareL2
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Neumann gradient projection in Hilbert L²

Section 8 of an earlier version and Section 9 of an earlier version. Poincaré on an open
bounded convex domain makes the range of the gradient closed. Projection
onto this range preserves the pairing against every H¹ test.
-/

public section

open scoped ENNReal NNReal RealInnerProductSpace

namespace IsotropicDrift.Foundations.Bogovskii

open PDE MeasureTheory

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

private def graphGradient : H1Graph U →L[ℝ] HilbertVectorLp U 2 :=
  (ContinuousLinearMap.snd ℝ (ScalarLp U 2) (HilbertVectorLp U 2)).comp
    (weakGradientGraph U 2).toSubmodule.subtypeL

private def valueMap : H1Graph U →L[ℝ] ScalarLp U 2 :=
  (ContinuousLinearMap.fst ℝ (ScalarLp U 2) (HilbertVectorLp U 2)).comp
    (weakGradientGraph U 2).toSubmodule.subtypeL

private def integralValueMap [IsFiniteMeasure (volumeOn U)] : H1Graph U →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (ScalarLp U 2) (Lp.const 2 (volumeOn U) (1 : ℝ))).comp
    valueMap

private theorem integralValueMap_apply [IsFiniteMeasure (volumeOn U)] (z : H1Graph U) :
    integralValueMap z = ∫ x in U, z.toH1Function x := by
  change inner ℝ (Lp.const 2 (volumeOn U) (1 : ℝ)) z.1.1 = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := volumeOn U) (c := (1 : ℝ))] with x hx
  simp only [hx, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one,
    H1Graph.toH1Function_toFun]

private def meanZeroSubmodule [IsFiniteMeasure (volumeOn U)] : ClosedSubmodule ℝ (H1Graph U) :=
  ⟨integralValueMap.toLinearMap.ker, integralValueMap.isClosed_ker⟩

private def centeredGradient [IsFiniteMeasure (volumeOn U)] :
    (meanZeroSubmodule (U := U)) →L[ℝ] HilbertVectorLp U 2 :=
  graphGradient.comp meanZeroSubmodule.toSubmodule.subtypeL

private theorem range_centeredGradient (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty)
    [IsFiniteMeasure (volumeOn U)] :
    Set.range (centeredGradient (U := U)) = Set.range (graphGradient (U := U)) := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.1, rfl⟩
  · rintro ⟨z, rfl⟩
    let u := z.toH1Function.subAverage
    let w := u.toW1pFunction.toW1pGraph
    have hw : w ∈ meanZeroSubmodule (U := U) := by
      change integralValueMap w = 0
      have hmean := z.toH1Function.meanZeroOn_subAverage (hU.volume_pos hne) hU.volume_lt_top
      rw [integralValueMap_apply, H1Graph.toH1Function_toFun]
      exact (integral_congr_ae u.toW1pFunction.coeFn_toW1pGraph_fst).trans hmean
    refine ⟨⟨w, hw⟩, ?_⟩
    change graphGradient w = graphGradient z
    apply Lp.ext
    filter_upwards [u.toW1pFunction.coeFn_toW1pGraph_snd] with x hx
    change w.1.2 x = z.1.2 x
    rw [hx]
    change (z.toH1Function.subAverage.grad x).toHilbertVec = z.1.2 x
    rw [H1Function.grad_subAverage, H1Graph.toH1Function_grad, Vec.toHilbertVec_toVec]

private theorem centeredGradient_norm_bound
    (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty)
    {D : ℝ} (hD : HasEuclideanDiameterLE U D) (hD0 : 0 ≤ D)
    [IsFiniteMeasure (volumeOn U)] (z : meanZeroSubmodule (U := U)) :
    ‖z‖ ≤ max ((2 : ℝ) ^ d * D) 1 * ‖centeredGradient z‖ := by
  let u := z.1.toH1Function
  have hmean : MeanZeroOn U u := by
    change (∫ x in U, z.1.toH1Function x) = 0
    rw [← integralValueMap_apply]
    exact z.2
  have havg : integralAverage U u = 0 := by
    unfold integralAverage
    rw [show ∫ x in U, u x = 0 from hmean, mul_zero]
  have hbound := centeredPoincare_sq_on_boundedConvexDomain hU hD hD0 hne u
  simp only [havg, sub_zero] at hbound
  rw [u.setIntegral_sq_toFun_eq_norm_sq, u.setIntegral_vecNormSq_grad_eq_norm_sq] at hbound
  simp only [u, H1Graph.toW1pGraph_toH1Function, h1GradientCLM_apply] at hbound
  have hvalue : ‖z.1.1.1‖ ≤ (2 : ℝ) ^ d * D * ‖centeredGradient z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact hbound
  change ‖z.1‖ ≤ _
  rw [H1Graph.norm_eq_max]
  apply max_le
  · exact hvalue.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (one_mul ‖centeredGradient z‖).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private theorem isClosed_range_of_norm_le
    {E F : Type*} [NormedAddCommGroup E] [CompleteSpace E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) {K : ℝ≥0}
    (h : ∀ z, ‖z‖ ≤ (K : ℝ) * ‖f z‖) : IsClosed (Set.range f) :=
  (f.antilipschitz_of_bound h).isClosed_range f.uniformContinuous

private theorem isClosed_range_centeredGradient
    (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty)
    {D : ℝ} (hD : HasEuclideanDiameterLE U D) (hD0 : 0 ≤ D)
    [IsFiniteMeasure (volumeOn U)] :
    IsClosed (Set.range (centeredGradient (U := U))) := by
  let K : ℝ≥0 := ⟨max ((2 : ℝ) ^ d * D) 1, zero_le_one.trans (le_max_right _ _)⟩
  apply isClosed_range_of_norm_le (E := ↥(meanZeroSubmodule (U := U)))
    (F := HilbertVectorLp U 2) (centeredGradient (U := U)) (K := K)
  intro z
  exact centeredGradient_norm_bound hU hne hD hD0 z

private theorem isClosed_range_gradient (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty)
    {D : ℝ} (hD : HasEuclideanDiameterLE U D) (hD0 : 0 ≤ D) :
    IsClosed (Set.range (graphGradient (U := U))) := by
  let : IsFiniteMeasure (volumeOn U) := hU.isFiniteMeasure_volumeOn
  exact range_centeredGradient hU hne ▸ isClosed_range_centeredGradient hU hne hD hD0

/-- The closed subspace of unrestricted H¹ gradients on a round ball. -/
def ballGradientSubmodule (c : Vec d) {R : ℝ} (hR : 0 < R) :
    ClosedSubmodule ℝ (HilbertVectorLp (euclideanBall c R) 2) where
  toSubmodule := (graphGradient (U := euclideanBall c R)).toLinearMap.range
  isClosed' := isClosed_range_gradient (isOpenBoundedConvexDomain_euclideanBall c hR)
    (euclideanBall_nonempty c hR)
    (hasEuclideanDiameterLE_euclideanBall c hR) (by positivity)

/-- The linear Neumann gradient projection on a round ball in Euclidean L². -/
def ballGradientProjectionL2 (c : Vec d) {R : ℝ} (hR : 0 < R) :
    HilbertVectorLp (euclideanBall c R) 2 →L[ℝ] HilbertVectorLp (euclideanBall c R) 2 :=
  (ballGradientSubmodule c hR).toSubmodule.starProjection

/-- The Neumann projection is contractive in Euclidean L². -/
theorem norm_ballGradientProjectionL2_le (c : Vec d) {R : ℝ} (hR : 0 < R)
    (F : HilbertVectorLp (euclideanBall c R) 2) :
    ‖ballGradientProjectionL2 c hR F‖ ≤ ‖F‖ :=
  (ballGradientSubmodule c hR).toSubmodule.norm_starProjection_apply_le F

/-- Applying the Hilbert projection twice gives the same field. -/
theorem ballGradientProjectionL2_idempotent (c : Vec d) {R : ℝ} (hR : 0 < R)
    (F : HilbertVectorLp (euclideanBall c R) 2) :
    ballGradientProjectionL2 c hR (ballGradientProjectionL2 c hR F) =
      ballGradientProjectionL2 c hR F := by
  let S := (ballGradientSubmodule c hR).toSubmodule
  exact S.starProjection_mem_subspace_eq_self (S.orthogonalProjectionOnto F)

/-- The solenoidal complement is also contractive in Euclidean L². -/
theorem norm_sub_ballGradientProjectionL2_le (c : Vec d) {R : ℝ} (hR : 0 < R)
    (F : HilbertVectorLp (euclideanBall c R) 2) :
    ‖F - ballGradientProjectionL2 c hR F‖ ≤ ‖F‖ := by
  let S := (ballGradientSubmodule c hR).toSubmodule
  change ‖F - S.starProjection F‖ ≤ ‖F‖
  rw [← S.starProjection_orthogonal_val]
  exact S.orthogonal.norm_starProjection_apply_le F

/-- The projected current is the weak gradient of a function on the ball. -/
theorem exists_h1_gradient_ballGradientProjectionL2
    (c : Vec d) {R : ℝ} (hR : 0 < R) (F : HilbertVectorLp (euclideanBall c R) 2) :
    ∃ u : H1Function (euclideanBall c R),
      MeanZeroOn (euclideanBall c R) u ∧
      h1GradientCLM u.toW1pFunction.toW1pGraph = ballGradientProjectionL2 c hR F := by
  let S := (ballGradientSubmodule c hR).toSubmodule
  have hmem : ballGradientProjectionL2 c hR F ∈ S :=
    (S.orthogonalProjectionOnto F).2
  change ballGradientProjectionL2 c hR F ∈ (graphGradient
    (U := euclideanBall c R)).toLinearMap.range at hmem
  let hU := isOpenBoundedConvexDomain_euclideanBall c hR
  let : IsFiniteMeasure (volumeOn (euclideanBall c R)) := hU.isFiniteMeasure_volumeOn
  have hne : (euclideanBall c R).Nonempty :=
    euclideanBall_nonempty c hR
  have hproj : ballGradientProjectionL2 c hR F ∈
      Set.range (centeredGradient (U := euclideanBall c R)) :=
    (range_centeredGradient hU hne).symm ▸
      (show ballGradientProjectionL2 c hR F ∈ Set.range graphGradient from
        LinearMap.mem_range.mp hmem)
  obtain ⟨z, hz⟩ := hproj
  refine ⟨z.1.toH1Function, ?_, ?_⟩
  · change (∫ x in euclideanBall c R, z.1.toH1Function x) = 0
    rw [← integralValueMap_apply]
    exact z.2
  · rw [H1Graph.toW1pGraph_toH1Function, h1GradientCLM_apply]
    exact hz

/-- The projection preserves the current pairing against every H¹ gradient,
including tests with arbitrary trace. -/
theorem setIntegral_vecDot_ballGradientProjectionL2
    (c : Vec d) {R : ℝ} (hR : 0 < R) {F : Vec d → Vec d}
    (hF : MemVectorL2On (euclideanBall c R) F) (u : H1Function (euclideanBall c R)) :
    (∫ x in euclideanBall c R, vecDot
      ((ballGradientProjectionL2 c hR hF.toHilbertVectorLp x).toVec) (u.grad x)) =
    ∫ x in euclideanBall c R, vecDot (F x) (u.grad x) := by
  let S := (ballGradientSubmodule c hR).toSubmodule
  let g := graphGradient u.toW1pFunction.toW1pGraph
  let P := ballGradientProjectionL2 c hR hF.toHilbertVectorLp
  have hg : g ∈ S := by
    change g ∈ (graphGradient (U := euclideanBall c R)).toLinearMap.range
    exact LinearMap.mem_range.mpr ⟨u.toW1pFunction.toW1pGraph, rfl⟩
  have horth := S.starProjection_inner_eq_zero hF.toHilbertVectorLp g hg
  change inner ℝ (hF.toHilbertVectorLp - P) g = 0 at horth
  rw [inner_sub_left, sub_eq_zero] at horth
  have hP : (⇑P) =ᵐ[volumeOn (euclideanBall c R)]
      toHilbertVecField (fun x => (P x).toVec) := by
    exact Filter.Eventually.of_forall (fun x => (Vec.toHilbertVec_toVec (P x)).symm)
  exact (setIntegral_vecDot_eq_inner_of_ae_eq P g _ _ hP
    u.toW1pFunction.coeFn_toW1pGraph_snd).trans
    (horth.symm.trans (setIntegral_vecDot_eq_inner_of_ae_eq _ g _ _
      hF.coeFn_toHilbertVectorLp u.toW1pFunction.coeFn_toW1pGraph_snd).symm)

/-- An existing weak gradient is fixed by the ball projection. -/
theorem ballGradientProjectionL2_h1_gradient (c : Vec d) {R : ℝ} (hR : 0 < R)
    (u : H1Function (euclideanBall c R)) :
    ballGradientProjectionL2 c hR (h1GradientCLM u.toW1pFunction.toW1pGraph) =
      h1GradientCLM u.toW1pFunction.toW1pGraph := by
  apply ((ballGradientSubmodule c hR).toSubmodule.starProjection_eq_self_iff).2
  change h1GradientCLM u.toW1pFunction.toW1pGraph ∈
    (graphGradient (U := euclideanBall c R)).toLinearMap.range
  exact LinearMap.mem_range.mpr ⟨u.toW1pFunction.toW1pGraph, rfl⟩

/-- The unrestricted weak current pairing identifies the Hilbert
projection of the current. -/
theorem h1_gradient_eq_ballGradientProjectionL2
    (c : Vec d) {R : ℝ} (hR : 0 < R) {F : Vec d → Vec d}
    (hF : MemVectorL2On (euclideanBall c R) F) (u : H1Function (euclideanBall c R))
    (hu : ∀ ψ : H1Function (euclideanBall c R),
      (∫ x in euclideanBall c R, vecDot (u.grad x) (ψ.grad x)) =
        ∫ x in euclideanBall c R, vecDot (F x) (ψ.grad x)) :
    h1GradientCLM u.toW1pFunction.toW1pGraph = ballGradientProjectionL2 c hR hF.toHilbertVectorLp := by
  let U := euclideanBall c R
  let S := (ballGradientSubmodule c hR).toSubmodule
  let v := h1GradientCLM u.toW1pFunction.toW1pGraph
  have hv : v ∈ S := by
    change v ∈ (graphGradient (U := U)).toLinearMap.range
    exact LinearMap.mem_range.mpr ⟨u.toW1pFunction.toW1pGraph, rfl⟩
  symm
  apply S.eq_starProjection_of_mem_of_inner_eq_zero hv
  intro w hw
  change w ∈ (graphGradient (U := U)).toLinearMap.range at hw
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hw
  let φ := z.toH1Function
  have hφ : h1GradientCLM φ.toW1pFunction.toW1pGraph = w := by
    rw [H1Graph.toW1pGraph_toH1Function]
    exact hz
  have hw' := φ.toW1pFunction.coeFn_toW1pGraph_snd
  rw [← h1GradientCLM_apply, hφ] at hw'
  have H₁ := setIntegral_vecDot_eq_inner_of_ae_eq v w _ _
    u.toW1pFunction.coeFn_toW1pGraph_snd hw'
  have H₂ := setIntegral_vecDot_eq_inner_of_ae_eq hF.toHilbertVectorLp w _ _
    hF.coeFn_toHilbertVectorLp hw'
  simp only [H1Function.toW1pFunction_grad] at H₁ H₂
  rw [inner_sub_left, ← H₁, ← H₂, hu φ, sub_self]

/-- The zero-extended residual annihilates ambient smooth gradients, so its
distributional divergence vanishes. -/
theorem integral_vecDot_ballGradientProjectionL2_residual
    (c : Vec d) {R : ℝ} (hR : 0 < R) {F : Vec d → Vec d}
    (hF : MemVectorL2On (euclideanBall c R) F) {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ x, vecDot ((euclideanBall c R).indicator
      (fun y => F y - (ballGradientProjectionL2 c hR hF.toHilbertVectorLp y).toVec) x)
      (classicalGradient φ x)) = 0 := by
  let U := euclideanBall c R
  let P := ballGradientProjectionL2 c hR hF.toHilbertVectorLp
  let u := H1Function.ofContDiffOnIsOpenBoundedConvexDomain
    (isOpenBoundedConvexDomain_euclideanBall c hR) hφ
  have hG : MemVectorL2On U (fun x => (P x).toVec) := nativeRepresentative_memVectorL2On P
  have h := setIntegral_vecDot_ballGradientProjectionL2 c hR hF u
  have hgrad : u.grad = classicalGradient φ := H1Function.ofContDiffOnIsOpenBoundedConvexDomain_grad _ _
  rw [← hgrad]
  change (∫ x, vecDot (U.indicator (fun y => F y - (P y).toVec) x) (u.grad x)) = 0
  have hpoint :
      (fun x => vecDot (U.indicator (fun y => F y - (P y).toVec) x) (u.grad x)) =
        U.indicator (fun x => vecDot (F x) (u.grad x) - vecDot ((P x).toVec) (u.grad x)) := by
    funext x
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx, vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    · simp only [Set.indicator_of_notMem hx, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  rw [hpoint, integral_indicator (measurableSet_euclideanBall c R),
    integral_sub (integrableOn_vecDot_of_memVectorL2On hF u.gradMemL2)
      (integrableOn_vecDot_of_memVectorL2On hG u.gradMemL2)]
  exact sub_eq_zero.mpr h.symm

end

end IsotropicDrift.Foundations.Bogovskii
