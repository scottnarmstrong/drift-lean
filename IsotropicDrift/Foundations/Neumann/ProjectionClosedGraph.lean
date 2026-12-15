/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.GraphPairing
public import IsotropicDrift.Foundations.Neumann.Round
public import IsotropicDrift.Foundations.Neumann.RoundGradientLp
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Quantitative bounds from invariance of the gradient projection

For a fixed round domain, finite-exponent invariance under the energy
projection yields the operator norm required in Section 4 of an earlier version. The argument uses the closed graph theorem with the continuous
inclusion of Lᵖ into L² on a finite-measure set.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

private def lpInclusionLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasure (volumeOn U)] {p : ℝ≥0∞}
    (hp : (2 : ℝ≥0∞) ≤ p) : MeasureTheory.Lp E p (volumeOn U) →ₗ[ℝ] MeasureTheory.Lp E 2 (volumeOn U) where
  toFun f := ⟨f.1, MeasureTheory.Lp.antitone hp f.2⟩
  map_add' _ _ := by apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; rfl

private theorem lpInclusionLinear_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasure (volumeOn U)] {p : ℝ≥0∞}
    (hp : (2 : ℝ≥0∞) ≤ p) : Function.Injective (lpInclusionLinear (E := E) (U := U) hp) := by
  intro a b h
  apply Subtype.ext
  exact congrArg (fun f : MeasureTheory.Lp E 2 (volumeOn U) => f.1) h

/-- The continuous inclusion from finite (L^p) into (L^2) on a bounded domain. -/
def lpInclusion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasure (volumeOn U)] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p) : MeasureTheory.Lp E (ENNReal.ofReal p) (volumeOn U) →L[ℝ] MeasureTheory.Lp E 2 (volumeOn U) := by
  let hp' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  let C := (volumeOn U) (univ : Set (Vec d)) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal)
  refine (lpInclusionLinear hp').mkContinuous C.toReal fun g => ?_
  have hC : C ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by linarith : 0 ≤ p), sub_nonneg,
      one_div, one_div]
    exact (inv_le_inv₀ (by linarith : 0 < p) (by norm_num : 0 < (2 : ℝ))).mpr hp
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp' (MeasureTheory.Lp.aestronglyMeasurable g)
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def, mul_comm C.toReal, ← ENNReal.toReal_mul]
  change (eLpNorm (⇑g) 2 (volumeOn U)).toReal ≤
    (eLpNorm (⇑g) (ENNReal.ofReal p) (volumeOn U) * C).toReal
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (MeasureTheory.Lp.eLpNorm_ne_top g) hC) h

/-- The finite-measure (L^p) inclusion is injective. -/
theorem lpInclusion_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasure (volumeOn U)] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p) :
    Function.Injective (lpInclusion (E := E) (U := U) hp) := by
  have h : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  exact lpInclusionLinear_injective (E := E) (U := U) h

/-- Inclusion keeps the underlying almost-everywhere value function. -/
theorem lpInclusion_coeFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasure (volumeOn U)] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p)
    (F : MeasureTheory.Lp E (ENNReal.ofReal p) (volumeOn U)) : ⇑(lpInclusion hp F) = ⇑F := by
  simp only [lpInclusion]
  rfl

/-- A continuous linear map valued in the image of an injective inclusion
has a continuous lift between Banach spaces. -/
theorem exists_bounded_lift
    {X Y H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Y →L[ℝ] H) (hJ : Function.Injective J) (P : X →L[ℝ] H)
    (hinv : ∀ x, P x ∈ LinearMap.range J.toLinearMap) :
    ∃ Q : X →L[ℝ] Y, ∀ x, J (Q x) = P x := by
  let R := LinearMap.range J.toLinearMap
  let I : Y ≃ₗ[ℝ] R := LinearEquiv.ofInjective J.toLinearMap hJ
  let L : X →ₗ[ℝ] Y := I.symm.toLinearMap.comp (P.toLinearMap.codRestrict R hinv)
  have hL (x : X) : J (L x) = P x := by
    change ((I (I.symm ⟨P x, hinv x⟩) : R) : H) = P x
    rw [I.apply_symm_apply]
  have heq : (L.graph : Set (X × Y)) = {z | J z.2 = P z.1} := by
    ext z
    change z ∈ L.graph ↔ J z.2 = P z.1
    rw [LinearMap.mem_graph_iff, ← hL]
    exact ⟨congrArg J, fun h => hJ h⟩
  have hc : IsClosed (L.graph : Set (X × Y)) := by
    rw [heq]
    exact isClosed_eq (J.continuous.comp continuous_snd)
      (P.continuous.comp continuous_fst)
  exact ⟨ContinuousLinearMap.ofIsClosedGraph hc, hL⟩

private def gradientClosure (U : Set (Vec d)) : Submodule ℝ (HilbertVectorLp U 2) :=
  (LinearMap.range (h1GradientCLM (U := U)).toLinearMap).topologicalClosure

private instance : CompleteSpace (gradientClosure U) :=
  (LinearMap.range (h1GradientCLM (U := U)).toLinearMap).isClosed_topologicalClosure.completeSpace_coe

private theorem starProjection_eq_gradient_of_weakSolution {u : H1Function U} {F : Vec d → Vec d}
    (hu : IsWeakSolution u 0 F) :
    (gradientClosure U).starProjection hu.2.1.toHilbertVectorLp =
      h1GradientCLM u.toW1pFunction.toW1pGraph := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact subset_closure (LinearMap.mem_range_self _ _)
  · intro y hy
    let g := h1GradientCLM u.toW1pFunction.toW1pGraph
    let q := hu.2.1.toHilbertVectorLp
    have hSet : IsClosed {z : HilbertVectorLp U 2 | inner ℝ (q - g) z = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    apply closure_minimal ?_ hSet hy
    rintro z ⟨v, rfl⟩
    rw [mem_ofPred_eq, inner_sub_left, sub_eq_zero]
    let w := v.toH1Function
    have h := hu.2.2 w
    have h₀ : (∫ x in U, (0 : Vec d → ℝ) x * w x) = 0 := by
      simp only [Pi.zero_apply, zero_mul, integral_zero]
    rw [h₀, zero_add] at h
    rw [u.setIntegral_vecDot_grad_eq_inner,
      setIntegral_vecDot_eq_inner_of_ae_eq q (h1GradientCLM w.toW1pFunction.toW1pGraph)
        F w.grad hu.2.1.coeFn_toHilbertVectorLp w.toW1pFunction.coeFn_toW1pGraph_snd,
      H1Graph.toW1pGraph_toH1Function] at h
    exact h.symm

private theorem gradient_class_eq_lpInclusion [IsFiniteMeasure (volumeOn U)] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p)
    (u : H1Function U) (hG : GradMemLpOn U (ENNReal.ofReal p) u.grad) :
    lpInclusion hp hG.toHilbertVectorLp = h1GradientCLM u.toW1pFunction.toW1pGraph := by
  apply MeasureTheory.Lp.ext
  rw [lpInclusion_coeFn]
  exact hG.coeFn_toHilbertVectorLp.trans u.toW1pFunction.coeFn_toW1pGraph_snd.symm

private theorem lpInclusion_eq_l2_field [IsFiniteMeasure (volumeOn U)] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p) {F : Vec d → Vec d}
    (hF : GradMemLpOn U (ENNReal.ofReal p) F) (hF₂ : GradMemLpOn U 2 F) :
    lpInclusion hp hF.toHilbertVectorLp = hF₂.toHilbertVectorLp := by
  apply MeasureTheory.Lp.ext
  rw [lpInclusion_coeFn]
  exact hF.coeFn_toHilbertVectorLp.trans hF₂.coeFn_toHilbertVectorLp.symm

private theorem lpProjection_range [IsFiniteMeasure (volumeOn U)] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p)
    {u : H1Function U} {F : HilbertVectorLp U (ENNReal.ofReal p)}
    (hu : IsWeakSolution u 0 (fun x => (F x).toVec))
    (hG : GradMemLpOn U (ENNReal.ofReal p) u.grad) :
    (gradientClosure U).starProjection (lpInclusion hp F) ∈
      LinearMap.range (lpInclusion hp).toLinearMap := by
  have he : hu.2.1.toHilbertVectorLp = lpInclusion hp F := by
    apply MeasureTheory.Lp.ext
    rw [lpInclusion_coeFn]
    exact hu.2.1.coeFn_toHilbertVectorLp.trans
      (Filter.Eventually.of_forall fun x => Vec.toHilbertVec_toVec (F x))
  rw [← he, starProjection_eq_gradient_of_weakSolution hu,
    ← gradient_class_eq_lpInclusion hp u hG]
  exact LinearMap.mem_range_self _ _

private theorem exists_projection_norm_bound [IsFiniteMeasure (volumeOn U)] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p)
    (hRange : ∀ F : HilbertVectorLp U (ENNReal.ofReal p),
      (gradientClosure U).starProjection (lpInclusion hp F) ∈ LinearMap.range (lpInclusion hp).toLinearMap) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H1Function U) {F : Vec d → Vec d} (_hu : IsWeakSolution u 0 F)
      (hF : GradMemLpOn U (ENNReal.ofReal p) F) (hG : GradMemLpOn U (ENNReal.ofReal p) u.grad),
        ‖hG.toHilbertVectorLp‖ ≤ C * ‖hF.toHilbertVectorLp‖ := by
  let J : HilbertVectorLp U (ENNReal.ofReal p) →L[ℝ] HilbertVectorLp U 2 := lpInclusion hp
  obtain ⟨P, hP⟩ := exists_bounded_lift J (lpInclusion_injective hp)
    ((gradientClosure U).starProjection.comp J) hRange
  change ∀ x, lpInclusion hp (P x) = (gradientClosure U).starProjection (lpInclusion hp x) at hP
  refine ⟨‖P‖, norm_nonneg _, fun u F hu hF hG => ?_⟩
  have hEq : P hF.toHilbertVectorLp = hG.toHilbertVectorLp := by
    apply lpInclusion_injective hp
    rw [hP, lpInclusion_eq_l2_field hp hF hu.2.1, starProjection_eq_gradient_of_weakSolution hu,
      gradient_class_eq_lpInclusion hp u hG]
  rw [← hEq]
  exact P.le_opNorm _

private theorem gradMemLpOn_toVec (p : ℝ≥0∞) (F : HilbertVectorLp U p) :
    GradMemLpOn U p (fun x => (F x).toVec) := by
  apply gradMemLpOn_iff_memLp_toHilbertVecField.mpr
  have he : toHilbertVecField (fun x => (F x).toVec) = ⇑F :=
    funext fun x => Vec.toHilbertVec_toVec (F x)
  rw [he]
  exact MeasureTheory.Lp.memLp F

/-- The centered annulus gradient projection is bounded on every finite
Lᵖ with p ≥ 2. The radius parameters and exponent determine the constant. -/
theorem exists_gradient_projection_bound_on_roundAnnulus_zero
    (hd : 2 ≤ d) {a b p : ℝ} (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p) :
    let U := roundAnnulus (0 : Vec d) a b
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H1Function U) {F : Vec d → Vec d} (_hu : IsWeakSolution u 0 F)
      (hF : GradMemLpOn U (ENNReal.ofReal p) F), ∃ hG : GradMemLpOn U (ENNReal.ofReal p) u.grad,
        ‖hG.toHilbertVectorLp‖ ≤ C * ‖hF.toHilbertVectorLp‖ := by
  let U := roundAnnulus (0 : Vec d) a b
  have hb := ha.trans hab
  have hUb := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d)
    hb).isBoundedDomain.isBounded.subset (roundAnnulus_subset_ball 0 a hb)
  have hUtop : volume U < ∞ := hUb.measure_lt_top
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUtop.ne
  let : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
  have hp₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨_, _, hSolve⟩ := exists_weakSolution_on_scaled_roundAnnulus hd ha hab
  have hSolve' {F : Vec d → Vec d} (hf : GradMemLpOn U 2 F) :
      ∃ u : H1Function U, IsWeakSolution u 0 F := by
    have he : roundAnnulus (0 : Vec d) (1*a) (1*b) = U := by simp [U]
    have hf' : GradMemLpOn (roundAnnulus 0 (1*a) (1*b)) 2 F := he.symm ▸ hf
    have h₀ : MeanZeroOn (roundAnnulus (0 : Vec d) (1*a) (1*b)) (0 : Vec d → ℝ) := by
      simp only [MeanZeroOn, Pi.zero_apply, integral_zero]
    obtain ⟨u, _, hu, _⟩ := hSolve (0 : Vec d) 1 one_pos MemLp.zero h₀ hf'
    exact he ▸ ⟨u, hu⟩
  obtain ⟨C, hC, h⟩ := exists_projection_norm_bound (U := U) hp fun F => by
    have hF := gradMemLpOn_toVec (ENNReal.ofReal p) F
    have hF₂ : GradMemLpOn U 2 (fun x => (F x).toVec) := fun i => (hF i).mono_exponent hp₂
    obtain ⟨u, hu⟩ := hSolve' hF₂
    exact lpProjection_range hp hu (hu.gradMemLpOn_roundAnnulus_zero hd ha hab hp hF)
  exact ⟨C, hC, fun u F hu hF =>
    ⟨hu.gradMemLpOn_roundAnnulus_zero hd ha hab hp hF, h u hu hF _⟩⟩

/-- The centered round-ball gradient projection is bounded on every
finite Lᵖ with p ≥ 2. -/
theorem exists_gradient_projection_bound_on_euclideanBall_zero
    (hd : 2 ≤ d) {r p : ℝ} (hr : 0 < r) (hp : 2 ≤ p) :
    let U := euclideanBall (0 : Vec d) r
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H1Function U) {F : Vec d → Vec d} (_hu : IsWeakSolution u 0 F)
      (hF : GradMemLpOn U (ENNReal.ofReal p) F), ∃ hG : GradMemLpOn U (ENNReal.ofReal p) u.grad,
        ‖hG.toHilbertVectorLp‖ ≤ C * ‖hF.toHilbertVectorLp‖ := by
  let U := euclideanBall (0 : Vec d) r
  have hUtop : volume U < ∞ := (isOpenBoundedConvexDomain_euclideanBall 0 hr).volume_lt_top
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUtop.ne
  let : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
  have hp₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨C, hC, h⟩ := exists_projection_norm_bound (U := U) hp fun F => by
    have hF := gradMemLpOn_toVec (ENNReal.ofReal p) F
    have hF₂ : GradMemLpOn U 2 (fun x => (F x).toVec) := fun i => (hF i).mono_exponent hp₂
    obtain ⟨u, _, hu, _⟩ := exists_weakSolution_on_euclideanBall (0 : Vec d) hr (f := 0) MemLp.zero
      (by simp only [MeanZeroOn, Pi.zero_apply, integral_zero]) hF₂
    exact lpProjection_range hp hu (hu.gradMemLpOn_euclideanBall_zero hd hr hp hF)
  exact ⟨C, hC, fun u F hu hF => ⟨hu.gradMemLpOn_euclideanBall_zero hd hr hp hF, h u hu hF _⟩⟩

end

end IsotropicDrift.Foundations.Neumann
