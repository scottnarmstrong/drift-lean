/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Sobolev.W1p.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The Riesz operator `ℛ H = ∇ξ`, `-Δξ = ∇·H`

Support for the proof step `l.rough#perturb` (Section 6).  For `H ∈ L²(ℝ^d; ℂ^d)` let
`ℛ H` be the gradient field in the closure of the gradients of test functions with
`∫ ℛH · ∇φ = -∫ H · ∇φ` for every `φ ∈ C_c^∞(ℝ^d)`: it is minus the orthogonal projection of
`H` onto that closure.  The operator is complex linear and has norm at most one on `L²`.

* `graphNodeBGradSpace d` is the closure of the test gradients in `L²(ℝ^d; ℂ^d)`;
* `graphNodeBRiesz d` is `ℛ`;
* `graphNodeB_riesz_unique` characterizes `ℛ H`;
* `graphNodeB_riesz_of_testGrad` is `ℛ(∇φ) = -∇φ`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology ComplexConjugate InnerProductSpace

namespace IsotropicDrift.GraphNodesB

variable {d : ℕ}

/-- `ℂ^d` with the Euclidean norm. -/
abbrev GraphNodeBCVec (d : ℕ) : Type := PiLp 2 (fun _ : Fin d => ℂ)

/-- `L²(ℝ^d; ℂ^d)`. -/
abbrev GraphNodeBL2 (d : ℕ) : Type := Lp (GraphNodeBCVec d) 2 (volume : Measure (Vec d))

/-- The complex field with real part `u` and imaginary part `v`. -/
@[expose] noncomputable def graphNodeBField (u v : Vec d → Vec d) (x : Vec d) :
    GraphNodeBCVec d :=
  WithLp.toLp 2 fun i => (u x i : ℂ) + Complex.I * (v x i : ℂ)

theorem graphNodeBField_apply (u v : Vec d → Vec d) (x : Vec d) (i : Fin d) :
    graphNodeBField u v x i = (u x i : ℂ) + Complex.I * (v x i : ℂ) := rfl

/-- The closed span of the gradients of the test functions in `L²(ℝ^d; ℂ^d)`. -/
@[expose] noncomputable def graphNodeBGradSpace (d : ℕ) : Submodule ℂ (GraphNodeBL2 d) :=
  (Submodule.span ℂ {V : GraphNodeBL2 d | ∃ φ : WeakTestFunction (univ : Set (Vec d)),
    V =ᵐ[volume] graphNodeBField φ.grad 0}).topologicalClosure

instance graphNodeBGradSpace_complete (d : ℕ) : CompleteSpace (graphNodeBGradSpace d) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The Riesz operator `ℛ H = ∇ξ`, where `∇ξ` is a gradient and `-Δξ = ∇·H`. -/
@[expose] noncomputable def graphNodeBRiesz (d : ℕ) : GraphNodeBL2 d →L[ℂ] GraphNodeBL2 d :=
  -((graphNodeBGradSpace d).starProjection)

theorem graphNodeB_riesz_mem (H : GraphNodeBL2 d) :
    graphNodeBRiesz d H ∈ graphNodeBGradSpace d :=
  (graphNodeBGradSpace d).neg_mem ((graphNodeBGradSpace d).starProjection_apply_mem H)

/-- `ℛ` has norm at most one on `L²`. -/
theorem graphNodeB_riesz_norm_le (H : GraphNodeBL2 d) : ‖graphNodeBRiesz d H‖ ≤ ‖H‖ := by
  change ‖-((graphNodeBGradSpace d).starProjection H)‖ ≤ ‖H‖
  rw [norm_neg]
  exact (graphNodeBGradSpace d).norm_starProjection_apply_le H

/-- **Characterization of `ℛ`**: `V = ℛ H` exactly when `V` is a gradient and `H + V` is
orthogonal to all gradients. -/
theorem graphNodeB_riesz_unique (H V : GraphNodeBL2 d) :
    V = graphNodeBRiesz d H ↔
      V ∈ graphNodeBGradSpace d ∧ H + V ∈ (graphNodeBGradSpace d)ᗮ := by
  constructor
  · rintro rfl
    refine ⟨graphNodeB_riesz_mem H, ?_⟩
    change H + -((graphNodeBGradSpace d).starProjection H) ∈ _
    rw [← sub_eq_add_neg]
    exact (graphNodeBGradSpace d).sub_starProjection_mem_orthogonal H
  · rintro ⟨hV, hO⟩
    have h : (graphNodeBGradSpace d).starProjection H = -V := by
      refine Submodule.eq_starProjection_of_mem_orthogonal
        ((graphNodeBGradSpace d).neg_mem hV) ?_
      rwa [sub_neg_eq_add]
    change V = -((graphNodeBGradSpace d).starProjection H)
    rw [h, neg_neg]

private theorem graphNodeB_test_memLp_field (φ : WeakTestFunction (univ : Set (Vec d))) :
    MemLp (graphNodeBField φ.grad 0) 2 (volume : Measure (Vec d)) := by
  have hcont : Continuous (graphNodeBField φ.grad (0 : Vec d → Vec d)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h : Continuous fun x => φ.grad x i :=
      (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    refine (Complex.continuous_ofReal.comp h).add ?_
    simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero]
    exact continuous_const
  refine hcont.memLp_of_hasCompactSupport (HasCompactSupport.intro φ.hasCompactSupport
    fun x hx => ?_)
  have h0 : ∀ i, φ.grad x i = 0 := fun i =>
    image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ.toFun y (basisVec i))
      fun h => hx (tsupport_fderiv_apply_subset ℝ (basisVec i) h)
  ext i
  have h : φ.partialDeriv i x = 0 := h0 i
  simp [graphNodeBField_apply, WeakTestFunction.grad, h]

/-- The class in `L²(ℝ^d; ℂ^d)` of the gradient of a test function. -/
noncomputable def graphNodeBTestGrad (φ : WeakTestFunction (univ : Set (Vec d))) :
    GraphNodeBL2 d :=
  (graphNodeB_test_memLp_field φ).toLp _

theorem graphNodeBTestGrad_coeFn (φ : WeakTestFunction (univ : Set (Vec d))) :
    graphNodeBTestGrad φ =ᵐ[volume] graphNodeBField φ.grad 0 :=
  (graphNodeB_test_memLp_field φ).coeFn_toLp

theorem graphNodeBTestGrad_mem (φ : WeakTestFunction (univ : Set (Vec d))) :
    graphNodeBTestGrad φ ∈ graphNodeBGradSpace d :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨φ, graphNodeBTestGrad_coeFn φ⟩)

/-- `ℛ(∇φ) = -∇φ`. -/
theorem graphNodeB_riesz_of_testGrad (φ : WeakTestFunction (univ : Set (Vec d))) :
    graphNodeBRiesz d (graphNodeBTestGrad φ) = -graphNodeBTestGrad φ := by
  refine ((graphNodeB_riesz_unique _ _).mpr
    ⟨(graphNodeBGradSpace d).neg_mem (graphNodeBTestGrad_mem φ), ?_⟩).symm
  rw [add_neg_cancel]
  exact zero_mem _

/-- The inner product with a test gradient is the integral of the dot product. -/
theorem graphNodeB_inner_testGrad (φ : WeakTestFunction (univ : Set (Vec d)))
    (F : GraphNodeBL2 d) :
    ⟪graphNodeBTestGrad φ, F⟫_ℂ = ∫ x, ∑ i, (φ.grad x i : ℂ) * F x i := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [graphNodeBTestGrad_coeFn φ] with x hx
  rw [hx, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [graphNodeBField_apply, RCLike.inner_apply]
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, Complex.conj_ofReal]
  ring

/-- Orthogonality to the gradients is orthogonality to the test gradients. -/
theorem graphNodeB_mem_orthogonal_iff (F : GraphNodeBL2 d) :
    F ∈ (graphNodeBGradSpace d)ᗮ ↔
      ∀ φ : WeakTestFunction (univ : Set (Vec d)),
        ∫ x, ∑ i, (φ.grad x i : ℂ) * F x i = 0 := by
  constructor
  · intro h φ
    rw [← graphNodeB_inner_testGrad]
    exact h _ (graphNodeBTestGrad_mem φ)
  · intro h
    unfold graphNodeBGradSpace
    rw [Submodule.orthogonal_closure]
    intro U hU
    refine Submodule.span_induction (p := fun U _ => ⟪U, F⟫_ℂ = 0) ?_ ?_ ?_ ?_ hU
    · rintro V ⟨φ, hV⟩
      have e : V = graphNodeBTestGrad φ :=
        Lp.ext (hV.trans (graphNodeBTestGrad_coeFn φ).symm)
      rw [e, graphNodeB_inner_testGrad]
      exact h φ
    · exact inner_zero_left _
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [inner_smul_left, ha, mul_zero]

/-- The zero test function. -/
private noncomputable def graphNodeBTestZero :
    WeakTestFunction (univ : Set (Vec d)) :=
  ⟨0, contDiff_const, HasCompactSupport.zero, subset_univ _⟩

private noncomputable def graphNodeBTestAdd (φ ψ : WeakTestFunction (univ : Set (Vec d))) :
    WeakTestFunction (univ : Set (Vec d)) :=
  ⟨fun x => φ.toFun x + ψ.toFun x, φ.contDiff.add ψ.contDiff,
    φ.hasCompactSupport.add ψ.hasCompactSupport, subset_univ _⟩

private noncomputable def graphNodeBTestSmul (a : ℝ)
    (φ : WeakTestFunction (univ : Set (Vec d))) :
    WeakTestFunction (univ : Set (Vec d)) :=
  ⟨fun x => a * φ.toFun x, contDiff_const.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, subset_univ _⟩

private theorem graphNodeBTestZero_grad (x : Vec d) (i : Fin d) :
    (graphNodeBTestZero (d := d)).grad x i = 0 := by
  change fderiv ℝ (0 : Vec d → ℝ) x (basisVec i) = 0
  rw [fderiv_zero]
  rfl

private theorem graphNodeBTestAdd_grad (φ ψ : WeakTestFunction (univ : Set (Vec d)))
    (x : Vec d) (i : Fin d) :
    (graphNodeBTestAdd φ ψ).grad x i = φ.grad x i + ψ.grad x i := by
  change fderiv ℝ (fun y => φ.toFun y + ψ.toFun y) x (basisVec i) =
    fderiv ℝ φ.toFun x (basisVec i) + fderiv ℝ ψ.toFun x (basisVec i)
  rw [fderiv_fun_add (φ.contDiff.differentiable (by simp) x)
    (ψ.contDiff.differentiable (by simp) x)]
  rfl

private theorem graphNodeBTestSmul_grad (a : ℝ) (φ : WeakTestFunction (univ : Set (Vec d)))
    (x : Vec d) (i : Fin d) :
    (graphNodeBTestSmul a φ).grad x i = a * φ.grad x i := by
  change fderiv ℝ (fun y => a * φ.toFun y) x (basisVec i) =
    a * fderiv ℝ φ.toFun x (basisVec i)
  rw [fderiv_const_mul (φ.contDiff.differentiable (by simp) x)]
  rfl

/-- Every element of the span of the test gradients has test gradients as real and imaginary
parts. -/
theorem graphNodeB_span_testGrad {S : GraphNodeBL2 d}
    (hS : S ∈ Submodule.span ℂ {V : GraphNodeBL2 d |
      ∃ φ : WeakTestFunction (univ : Set (Vec d)), V =ᵐ[volume] graphNodeBField φ.grad 0}) :
    ∃ φ ψ : WeakTestFunction (univ : Set (Vec d)),
      S =ᵐ[volume] graphNodeBField φ.grad ψ.grad := by
  refine Submodule.span_induction
    (p := fun (T : GraphNodeBL2 d) _ => ∃ φ ψ : WeakTestFunction (univ : Set (Vec d)),
      T =ᵐ[volume] graphNodeBField φ.grad ψ.grad) ?_ ?_ ?_ ?_ hS
  · rintro V ⟨φ, hV⟩
    refine ⟨φ, graphNodeBTestZero, hV.trans (Eventually.of_forall fun x => ?_)⟩
    ext i
    simp only [graphNodeBField_apply, graphNodeBTestZero_grad, Pi.zero_apply]
  · refine ⟨graphNodeBTestZero, graphNodeBTestZero, ?_⟩
    filter_upwards [Lp.coeFn_zero (GraphNodeBCVec d) 2 (volume : Measure (Vec d))] with x hx
    rw [hx]
    ext i
    have h : (graphNodeBTestZero (d := d)).partialDeriv i x = 0 :=
      graphNodeBTestZero_grad x i
    simp [graphNodeBField_apply, WeakTestFunction.grad, h]
  · rintro a b _ _ ⟨φ, ψ, ha⟩ ⟨φ', ψ', hb⟩
    refine ⟨graphNodeBTestAdd φ φ', graphNodeBTestAdd ψ ψ', ?_⟩
    filter_upwards [Lp.coeFn_add a b, ha, hb] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    ext i
    simp only [PiLp.add_apply, graphNodeBField_apply, graphNodeBTestAdd_grad,
      Complex.ofReal_add]
    ring
  · rintro c a _ ⟨φ, ψ, ha⟩
    refine ⟨graphNodeBTestAdd (graphNodeBTestSmul c.re φ) (graphNodeBTestSmul (-c.im) ψ),
      graphNodeBTestAdd (graphNodeBTestSmul c.im φ) (graphNodeBTestSmul c.re ψ), ?_⟩
    filter_upwards [Lp.coeFn_smul c a, ha] with x h1 h2
    rw [h1, Pi.smul_apply, h2]
    ext i
    simp only [PiLp.smul_apply, graphNodeBField_apply, graphNodeBTestAdd_grad,
      graphNodeBTestSmul_grad, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
      smul_eq_mul]
    conv_lhs => rw [← Complex.re_add_im c]
    linear_combination ((c.im : ℂ) * (ψ.grad x i : ℂ)) * Complex.I_mul_I

/-- A gradient field with compact support belongs to the gradient space: the gradient of a
compactly supported `H¹(ℝ^d)` function is an `L²` limit of test gradients. -/
theorem graphNodeB_h10_grad_mem {U : Set (Vec d)} (w : H10Function U)
    {F : GraphNodeBL2 d}
    (hF : F =ᵐ[volume] graphNodeBField (U.indicator w.toH1Function.grad) 0)
    (hU : MeasurableSet U) :
    F ∈ graphNodeBGradSpace d := by
  let ψ (n : ℕ) : WeakTestFunction (univ : Set (Vec d)) :=
    ⟨w.approx n, w.approx_smooth n, w.approx_hasCompactSupport n, subset_univ _⟩
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (b := atTop) (f := fun n => graphNodeBTestGrad (ψ n)) ?_
    (Eventually.of_forall fun n => graphNodeBTestGrad_mem (ψ n))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  -- the norm is bounded by the sum of the componentwise errors on `U`
  have hbound (n : ℕ) : eLpNorm (⇑(graphNodeBTestGrad (ψ n)) - ⇑F) 2 volume ≤
      ∑ i, eLpNorm (fun x => fderiv ℝ (w.approx n) x (basisVec i) -
        w.toH1Function.grad x i) 2 (volume.restrict U) := by
    let g (i : Fin d) : Vec d → ℝ := U.indicator fun x =>
      fderiv ℝ (w.approx n) x (basisVec i) - w.toH1Function.grad x i
    have hg (i : Fin d) : AEStronglyMeasurable (g i) volume := by
      refine (aestronglyMeasurable_indicator_iff hU).mpr (AEStronglyMeasurable.sub ?_
        (w.toH1Function.gradMemL2 i).aestronglyMeasurable)
      exact (((w.approx_smooth n).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable
    have hle : ∀ᵐ x ∂(volume : Measure (Vec d)),
        ‖(⇑(graphNodeBTestGrad (ψ n)) - ⇑F) x‖ ≤ ‖∑ i, ‖g i x‖‖ := by
      filter_upwards [graphNodeBTestGrad_coeFn (ψ n), hF] with x h1 h2
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _), Pi.sub_apply,
        h1, h2]
      have hsum : graphNodeBField (ψ n).grad 0 x -
          graphNodeBField (U.indicator w.toH1Function.grad) 0 x =
          ∑ i, PiLp.single 2 i ((g i x : ℝ) : ℂ) := by
        ext j
        have hj : (∑ i, PiLp.single 2 i ((g i x : ℝ) : ℂ) : GraphNodeBCVec d) j =
            ((g j x : ℝ) : ℂ) := by
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          simp only [PiLp.ofLp_single]
          rw [Finset.sum_pi_single]
          simp
        rw [hj, PiLp.sub_apply, graphNodeBField_apply, graphNodeBField_apply]
        simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, g]
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx, indicator_of_mem hx, Complex.ofReal_sub]
          rfl
        · rw [indicator_of_notMem hx, indicator_of_notMem hx]
          have h0 : (ψ n).grad x j = 0 :=
            image_eq_zero_of_notMem_tsupport
              (f := fun y => fderiv ℝ (w.approx n) y (basisVec j)) fun h =>
                hx (w.approx_support_subset n
                  (tsupport_fderiv_apply_subset ℝ (basisVec j) h))
          rw [h0]
          simp
      rw [hsum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [PiLp.norm_single, Complex.norm_real]
    refine (eLpNorm_mono_ae ((Lp.aestronglyMeasurable (graphNodeBTestGrad (ψ n))).sub
      (Lp.aestronglyMeasurable F)) hle).trans ?_
    have hsum : (fun x => ∑ i, ‖g i x‖) = ∑ i, fun x => ‖g i x‖ := by
      funext x
      rw [Finset.sum_apply]
    rw [hsum]
    refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [eLpNorm_norm _ (hg i), ← eLpNorm_indicator_eq_eLpNorm_restrict hU]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => zero_le) hbound
  have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    w.tendsto_approx_grad i
  rwa [Finset.sum_const_zero] at h

end IsotropicDrift.GraphNodesB

end
