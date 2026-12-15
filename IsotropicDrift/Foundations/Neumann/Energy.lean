/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.GraphPairing
public import PDEFoundation.Sobolev.H1.HilbertGraph
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Sobolev.Inequalities.ConvexPoincareL2
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weak Neumann energy estimates

The weak formulation tests against the full Sobolev space. This gives the
zero-normal pairing used in the annular correction and the gradient projection
in sections 04 and 10.
-/

@[expose] public section

open MeasureTheory PDE
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Neumann

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

private theorem scalarPairing (a b : ScalarLp U 2) :
    inner ℝ a b = ∫ x in U, a x * b x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Real.inner_apply]

private def oneLp [IsFiniteMeasure (volumeOn U)] : ScalarLp U 2 :=
  (memLp_const (μ := volumeOn U) (p := 2) (1 : ℝ)).toLp _

private theorem inner_oneLp [IsFiniteMeasure (volumeOn U)] (a : ScalarLp U 2) :
    inner ℝ oneLp a = ∫ x in U, a x := by
  rw [scalarPairing]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := volumeOn U) (p := 2) (1 : ℝ))]
    with x hx
  rw [show (oneLp : ScalarLp U 2) x = 1 from hx, one_mul]

private def meanZeroSubmodule [IsFiniteMeasure (volumeOn U)] :
    Submodule ℝ (H1HilbertGraph U) :=
  ((innerSL ℝ (oneLp : ScalarLp U 2)).comp
    H1HilbertGraph.valueCLM).ker

private theorem mem_meanZeroSubmodule [IsFiniteMeasure (volumeOn U)]
    (z : H1HilbertGraph U) :
    z ∈ meanZeroSubmodule ↔ MeanZeroOn U z.toH1Graph.toH1Function := by
  change inner ℝ oneLp z.value = 0 ↔ (∫ x in U, z.value x) = 0
  rw [inner_oneLp]

private instance [IsFiniteMeasure (volumeOn U)] :
    CompleteSpace (meanZeroSubmodule (U := U)) :=
  ((innerSL ℝ (oneLp : ScalarLp U 2)).comp
    H1HilbertGraph.valueCLM).isClosed_ker.completeSpace_coe

private theorem centered_value_le {C : ℝ}
    (hC : 0 ≤ C)
    (hP : ∀ u : H1Function U,
      (∫ x in U, (u x - integralAverage U u) ^ 2) ≤ C ^ 2 * ∫ x in U, vecNormSq (u.grad x))
    (z : H1HilbertGraph U) (hz : MeanZeroOn U z.toH1Graph.toH1Function) :
    ‖z.value‖ ≤ C * ‖z.gradient‖ := by
  let u := z.toH1Graph.toH1Function
  have h := hP u
  rw [integralAverage_eq_zero_of_meanZeroOn hz] at h
  simp only [sub_zero] at h
  rw [u.setIntegral_sq_toFun_eq_norm_sq, u.setIntegral_vecNormSq_grad_eq_norm_sq,
    H1Graph.toW1pGraph_toH1Function] at h
  change ‖z.value‖ ^ 2 ≤ C ^ 2 * ‖z.gradient‖ ^ 2 at h
  rw [← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

private theorem exists_graph_solution [IsFiniteMeasure (volumeOn U)] {C : ℝ}
    (hC : 0 ≤ C)
    (hP : ∀ z : H1HilbertGraph U, MeanZeroOn U z.toH1Graph.toH1Function →
      ‖z.value‖ ≤ C * ‖z.gradient‖)
    (f : ScalarLp U 2) (F : HilbertVectorLp U 2) :
    ∃ z : H1HilbertGraph U, MeanZeroOn U z.toH1Graph.toH1Function ∧
      (∀ v : H1HilbertGraph U, MeanZeroOn U v.toH1Graph.toH1Function →
        inner ℝ z.gradient v.gradient = inner ℝ f v.value + inner ℝ F v.gradient) ∧
      ‖z.gradient‖ ≤ C * ‖f‖ + ‖F‖ := by
  let M := meanZeroSubmodule (U := U)
  let T : M →L[ℝ] HilbertVectorLp U 2 :=
    H1HilbertGraph.gradientCLM.comp M.subtypeL
  have hbound (z : M) : ‖z‖ ≤ (C + 1) * ‖T z‖ := by
    have hz := hP z.1 ((mem_meanZeroSubmodule z.1).mp z.2)
    have hsq := WithLp.prod_norm_sq_eq_of_L2 z.1.1
    change ‖z‖ ^ 2 = ‖z.1.value‖ ^ 2 + ‖T z‖ ^ 2 at hsq
    have hs := (sq_le_sq₀ (norm_nonneg z.1.value) (mul_nonneg hC (norm_nonneg (T z)))).2 hz
    apply le_of_sq_le_sq _ (by positivity)
    rw [hsq, add_mul, one_mul]
    nlinarith only [hs, mul_nonneg (mul_nonneg hC (norm_nonneg (T z))) (norm_nonneg (T z))]
  let K : ℝ≥0 := ⟨C + 1, by positivity⟩
  have hanti := AddMonoidHomClass.antilipschitz_of_bound T.toAddMonoidHom
    (K := K) hbound
  let S := LinearMap.range T.toLinearMap
  have hS : IsClosed (S : Set (HilbertVectorLp U 2)) :=
    hanti.isClosed_range T.uniformContinuous
  let : CompleteSpace S := hS.completeSpace_coe
  let e : M ≃ₗ[ℝ] S :=
    LinearEquiv.ofInjective T.toLinearMap hanti.injective
  let L : S →ₗ[ℝ] ℝ :=
    (((innerSL ℝ f).comp H1HilbertGraph.valueCLM).toLinearMap.comp M.subtype).comp
      e.symm.toLinearMap + (innerSL ℝ F).toLinearMap.comp S.subtype
  have he (s : S) : T (e.symm s) = s := congrArg Subtype.val (e.apply_symm_apply s)
  have hL (s : S) : ‖L s‖ ≤ (C * ‖f‖ + ‖F‖) * ‖s‖ := by
    have hb := hP (e.symm s).1 ((mem_meanZeroSubmodule _).mp (e.symm s).2)
    change ‖(e.symm s).1.value‖ ≤ C * ‖T (e.symm s)‖ at hb
    rw [he] at hb
    change ‖inner ℝ f (e.symm s).1.value + inner ℝ F (s : HilbertVectorLp U 2)‖ ≤ _
    calc
      _ ≤ ‖inner ℝ f (e.symm s).1.value‖ + ‖inner ℝ F (s : HilbertVectorLp U 2)‖ :=
        norm_add_le _ _
      _ ≤ ‖f‖ * (C * ‖s‖) + ‖F‖ * ‖s‖ :=
        add_le_add ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hb (norm_nonneg f))) (abs_real_inner_le_norm _ _)
      _ = _ := by ring
  let l := L.mkContinuous (C * ‖f‖ + ‖F‖) hL
  let s := (InnerProductSpace.toDual ℝ S).symm l
  let z := e.symm s
  refine ⟨z.1, (mem_meanZeroSubmodule _).mp z.2, ?_, ?_⟩
  · intro v hv
    let w : M := ⟨v, (mem_meanZeroSubmodule v).mpr hv⟩
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := e w) (y := l)
    change inner ℝ (s : HilbertVectorLp U 2) (T w) =
      inner ℝ f (e.symm (e w)).1.value + inner ℝ F (T w) at h
    rw [e.symm_apply_apply, ← he s] at h
    exact h
  · change ‖T z‖ ≤ _
    rw [he, ← show ‖s‖ = ‖(s : HilbertVectorLp U 2)‖ from rfl,
      (InnerProductSpace.toDual ℝ S).symm.norm_map]
    exact L.mkContinuous_norm_le (by positivity) hL

/-- Weak Neumann equation for a scalar source and an added flux pairing.
Testing against all of `H¹(U)` specifies the normal pairing at the boundary. -/
def IsWeakSolution (u : H1Function U) (f : Vec d → ℝ) (F : Vec d → Vec d) : Prop :=
  MemL2On U f ∧ GradMemLpOn U 2 F ∧ ∀ v : H1Function U,
    (∫ x in U, vecDot (u.grad x) (v.grad x)) =
      (∫ x in U, f x * v x) + ∫ x in U, vecDot (F x) (v.grad x)

/-- Testing the full weak Neumann equation with one gives the scalar
compatibility condition on finite-volume domains. -/
theorem IsWeakSolution.meanZeroOn {u : H1Function U}
    {f : Vec d → ℝ} {F : Vec d → Vec d}
    (hUtop : volume U < ∞) (hu : IsWeakSolution u f F) :
    MeanZeroOn U f := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUtop.ne
  have h := hu.2.2 (H1Function.const 1)
  simp only [H1Function.grad_const, H1Function.const_apply, vecDot, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, integral_zero, mul_one, add_zero] at h
  exact h.symm

private theorem scalarPairing_toLp {f g : Vec d → ℝ}
    (hf : MemL2On U f) (hg : MemL2On U g) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x in U, f x * g x := by
  rw [scalarPairing]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem exists_weakSolution [IsFiniteMeasure (volumeOn U)]
    (hUpos : 0 < volume U) (hUtop : volume U < ∞) {C : ℝ}
    (hC : 0 ≤ C)
    (hP : ∀ z : H1HilbertGraph U, MeanZeroOn U z.toH1Graph.toH1Function →
      ‖z.value‖ ≤ C * ‖z.gradient‖)
    {f : Vec d → ℝ} (hf : MemL2On U f) (hf₀ : MeanZeroOn U f)
    {F : Vec d → Vec d} (hF : GradMemLpOn U 2 F) :
    ∃ u : H1Function U, MeanZeroOn U u ∧ IsWeakSolution u f F ∧
      Real.sqrt (∫ x in U, vecNormSq (u.grad x)) ≤
        C * ‖hf.toLp f‖ + ‖hF.toHilbertVectorLp‖ := by
  obtain ⟨z, hz, heq, henergy⟩ := exists_graph_solution hC hP (hf.toLp f)
    (hF.toHilbertVectorLp)
  let u := z.toH1Graph.toH1Function
  refine ⟨u, hz, ⟨hf, hF, ?_⟩, ?_⟩
  · intro v
    let w := v.subAverage
    let y := H1HilbertGraph.ofH1Graph w.toW1pFunction.toW1pGraph
    have hyGraph : y.toH1Graph = w.toW1pFunction.toW1pGraph :=
      H1HilbertGraph.toH1Graph_ofH1Graph _
    have hyValue : ⇑y.value =ᵐ[volumeOn U] w.toFun := by
      change ⇑y.toH1Graph.1.1 =ᵐ[volumeOn U] w.toFun
      rw [hyGraph]
      exact w.toW1pFunction.coeFn_toW1pGraph_fst
    have hyGrad : ⇑y.gradient =ᵐ[volumeOn U] toHilbertVecField w.grad := by
      change ⇑y.toH1Graph.1.2 =ᵐ[volumeOn U] toHilbertVecField w.grad
      rw [hyGraph]
      exact w.toW1pFunction.coeFn_toW1pGraph_snd
    have hy : MeanZeroOn U y.toH1Graph.toH1Function := by
      change (∫ x in U, y.value x) = 0
      rw [integral_congr_ae hyValue]
      exact v.meanZeroOn_subAverage hUpos hUtop
    have hyScalar : y.value = w.memL2.toLp w.toFun :=
      Lp.ext (hyValue.trans w.memL2.coeFn_toLp.symm)
    have h := heq y hy
    rw [← setIntegral_vecDot_eq_inner_of_ae_eq z.gradient y.gradient u.grad w.grad
      Filter.EventuallyEq.rfl hyGrad,
      hyScalar, scalarPairing_toLp hf w.memL2,
      ← setIntegral_vecDot_eq_inner_of_ae_eq (hF.toHilbertVectorLp) y.gradient F w.grad
        hF.coeFn_toHilbertVectorLp hyGrad] at h
    have hwGrad : w.grad = v.grad := funext v.grad_subAverage
    have hwValue :
        (∫ x in U, f x * w x) = ∫ x in U, f x * v x := by
      simp only [w, H1Function.subAverage_apply, mul_sub]
      rw [integral_sub (integrableOn_mul_of_memL2On hf v.memL2)
        ((hf.integrable (by norm_num)).mul_const _), integral_mul_const,
        show (∫ x in U, f x) = 0 from hf₀, zero_mul, sub_zero]
    rw [hwGrad, hwValue] at h
    exact h
  · rw [u.setIntegral_vecNormSq_grad_eq_norm_sq, H1Graph.toW1pGraph_toH1Function,
      Real.sqrt_sq (norm_nonneg _)]
    exact henergy

/-- The scalar Neumann energy response is a bounded linear map in (L^2).
For data meeting the compatibility condition, it returns the gradient
class of every weak Neumann solution. -/
theorem exists_scalarGradientResponse [IsFiniteMeasure (volumeOn U)] {C : ℝ}
    (hUpos : 0 < volume U) (hUtop : volume U < ∞) (hC : 0 ≤ C)
    (hP : ∀ u : H1Function U,
      (∫ x in U, (u x - integralAverage U u) ^ 2) ≤ C ^ 2 * ∫ x in U, vecNormSq (u.grad x)) :
    ∃ P : ScalarLp U 2 →L[ℝ] HilbertVectorLp U 2,
      ∀ {u : H1Function U} {f : Vec d → ℝ} (hu : IsWeakSolution u f 0),
        P (hu.1.toLp f) = u.gradMemL2.toHilbertVectorLp := by
  let M := meanZeroSubmodule (U := U)
  let T : M →L[ℝ] HilbertVectorLp U 2 := H1HilbertGraph.gradientCLM.comp M.subtypeL
  let V : M →L[ℝ] ScalarLp U 2 := H1HilbertGraph.valueCLM.comp M.subtypeL
  have hExist (f : ScalarLp U 2) : ∃ z : M,
      (∀ v : M, inner ℝ (T z) (T v) = inner ℝ f (V v)) ∧ ‖T z‖ ≤ C * ‖f‖ := by
    obtain ⟨z, hz, he, hn⟩ := exists_graph_solution hC (centered_value_le hC hP) f 0
    refine ⟨⟨z, (mem_meanZeroSubmodule z).mpr hz⟩, ?_, ?_⟩
    · intro v
      change inner ℝ z.gradient v.1.gradient = inner ℝ f v.1.value
      simpa only [inner_zero_left, add_zero] using
        he v.1 ((mem_meanZeroSubmodule v.1).mp v.2)
    · change ‖z.gradient‖ ≤ C * ‖f‖
      simpa only [norm_zero, add_zero] using hn
  choose z hz hn using hExist
  have huniq (f : ScalarLp U 2) (y : M)
      (hy : ∀ v : M, inner ℝ (T y) (T v) = inner ℝ f (V v)) : T (z f) = T y := by
    let w := z f - y
    have h : inner ℝ (T w) (T w) = 0 := by
      calc
        _ = inner ℝ (T (z f)) (T w) - inner ℝ (T y) (T w) := by
          conv_lhs => arg 2; rw [show T w = T (z f) - T y from T.map_sub _ _]
          exact inner_sub_left _ _ _
        _ = 0 := by rw [hz, hy, sub_self]
    exact sub_eq_zero.mp (by simpa only [w, map_sub] using inner_self_eq_zero.mp h)
  let L : ScalarLp U 2 →ₗ[ℝ] HilbertVectorLp U 2 :=
    { toFun := fun f => T (z f)
      map_add' := fun f g => by
        rw [← map_add]
        apply huniq
        intro v
        rw [map_add, inner_add_left, inner_add_left, hz, hz]
      map_smul' := fun c f => by
        change T (z (c • f)) = c • T (z f)
        rw [← map_smul]
        apply huniq
        intro v
        rw [map_smul, real_inner_smul_left, real_inner_smul_left, hz] }
  refine ⟨L.mkContinuous C hn, ?_⟩
  intro u f hu
  let w := u.subAverage
  let y : H1HilbertGraph U := H1HilbertGraph.ofH1Graph w.toW1pFunction.toW1pGraph
  have hyEq : y.toH1Graph = w.toW1pFunction.toW1pGraph :=
    H1HilbertGraph.toH1Graph_ofH1Graph _
  have hyValue : ⇑y.value =ᵐ[volumeOn U] w.toFun := by
    change ⇑y.toH1Graph.1.1 =ᵐ[volumeOn U] w.toFun
    rw [hyEq]
    exact w.toW1pFunction.coeFn_toW1pGraph_fst
  have hyGrad : ⇑y.gradient =ᵐ[volumeOn U] toHilbertVecField u.grad := by
    have hwGrad : w.grad = u.grad := funext u.grad_subAverage
    rw [← hwGrad]
    change ⇑y.toH1Graph.1.2 =ᵐ[volumeOn U] toHilbertVecField w.grad
    rw [hyEq]
    exact w.toW1pFunction.coeFn_toW1pGraph_snd
  let Y : M := ⟨y, (mem_meanZeroSubmodule y).mpr (by
    change (∫ x in U, y.value x) = 0
    rw [integral_congr_ae hyValue]
    exact u.meanZeroOn_subAverage hUpos hUtop)⟩
  have hY : T Y = u.gradMemL2.toHilbertVectorLp :=
    MeasureTheory.Lp.ext (hyGrad.trans u.gradMemL2.coeFn_toHilbertVectorLp.symm)
  change T (z (hu.1.toLp f)) = _
  rw [← hY]
  apply huniq
  intro v
  let q := v.1.toH1Graph.toH1Function
  have hqGrad : ⇑(T v) =ᵐ[volumeOn U] toHilbertVecField q.grad := Filter.EventuallyEq.rfl
  rw [← setIntegral_vecDot_eq_inner_of_ae_eq (T Y) (T v) u.grad q.grad hyGrad hqGrad]
  have hqValue : V v = q.memL2.toLp q.toFun :=
    MeasureTheory.Lp.ext q.memL2.coeFn_toLp.symm
  rw [hqValue, scalarPairing_toLp hu.1 q.memL2]
  simpa only [Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero, integral_zero, add_zero]
    using hu.2.2 q

/-- The variational Neumann energy principle on a positive finite-volume domain
with an L² Poincaré inequality. The source and flux costs are kept distinct. -/
theorem exists_weakSolution_of_poincare
    (hUpos : 0 < volume U) (hUtop : volume U < ∞) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ u : H1Function U,
      (∫ x in U, (u x - integralAverage U u) ^ 2) ≤ C ^ 2 * ∫ x in U, vecNormSq (u.grad x))
    {f : Vec d → ℝ} (hf : MemL2On U f) (hf₀ : MeanZeroOn U f)
    {F : Vec d → Vec d} (hF : GradMemLpOn U 2 F) :
    ∃ u : H1Function U, MeanZeroOn U u ∧ IsWeakSolution u f F ∧
      Real.sqrt (∫ x in U, vecNormSq (u.grad x)) ≤
        C * ‖hf.toLp f‖ + ‖hF.toHilbertVectorLp‖ := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUtop.ne
  exact exists_weakSolution hUpos hUtop hC (centered_value_le hC hP) hf hf₀ hF

/-- Mean-zero Neumann solvability on a bounded open convex domain with the
diameter-scaled scalar bound and constant-one flux bound. -/
theorem exists_weakSolution_on_boundedConvexDomain
    (hU : IsOpenBoundedConvexDomain U) {D : ℝ} (hD : 0 ≤ D)
    (hDiam : HasEuclideanDiameterLE U D) (hne : U.Nonempty)
    {f : Vec d → ℝ} (hf : MemL2On U f) (hf₀ : MeanZeroOn U f)
    {F : Vec d → Vec d} (hF : GradMemLpOn U 2 F) :
    ∃ u : H1Function U, MeanZeroOn U u ∧ IsWeakSolution u f F ∧
      Real.sqrt (∫ x in U, vecNormSq (u.grad x)) ≤
        ((2 : ℝ) ^ d * D) * ‖hf.toLp f‖ + ‖hF.toHilbertVectorLp‖ := by
  exact exists_weakSolution_of_poincare (hU.volume_pos hne) hU.volume_lt_top (by positivity)
    (centeredPoincare_sq_on_boundedConvexDomain hU hDiam hD hne) hf hf₀ hF

/-- Two weak Neumann solutions for the same data have equal gradients
almost everywhere, on any domain. -/
theorem IsWeakSolution.ae_eq_grad {u v : H1Function U}
    {f : Vec d → ℝ} {F : Vec d → Vec d}
    (hu : IsWeakSolution u f F) (hv : IsWeakSolution v f F) :
    u.grad =ᵐ[volumeOn U] v.grad := by
  let w := u - v
  let a := h1GradientCLM u.toW1pFunction.toW1pGraph
  let b := h1GradientCLM v.toW1pFunction.toW1pGraph
  have h := (hu.2.2 w).trans (hv.2.2 w).symm
  rw [u.setIntegral_vecDot_grad_eq_inner, v.setIntegral_vecDot_grad_eq_inner,
    H1Function.toW1pGraph_sub, map_sub] at h
  change inner ℝ a (a - b) = inner ℝ b (a - b) at h
  have hzero : inner ℝ (a - b) (a - b) = 0 := by rw [inner_sub_left, h, sub_self]
  have hab : a = b := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hGrad := u.toW1pFunction.coeFn_toW1pGraph_snd.symm.trans
    ((show ⇑a =ᵐ[volumeOn U] ⇑b from hab ▸ Filter.EventuallyEq.rfl).trans
      v.toW1pFunction.coeFn_toW1pGraph_snd)
  filter_upwards [hGrad] with x hx
  exact congrArg (fun z => z.toVec) hx

/-- The centered Poincaré inequality implies uniqueness up to an additive
constant for the weak Neumann problem. -/
theorem IsWeakSolution.ae_eq_add_const_of_poincare
    (hUtop : volume U < ∞) {C : ℝ}
    (hP : ∀ u : H1Function U, (∫ x in U, (u x - integralAverage U u) ^ 2) ≤
      C * ∫ x in U, vecNormSq (u.grad x))
    {u v : H1Function U} {f : Vec d → ℝ} {F : Vec d → Vec d}
    (hu : IsWeakSolution u f F) (hv : IsWeakSolution v f F) :
    u.toFun =ᵐ[volumeOn U] fun x => v x + integralAverage U (u - v).toFun := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUtop.ne
  let w := u - v
  have hg : (fun x => vecNormSq (w.grad x)) =ᵐ[volumeOn U] fun _ => 0 := by
    filter_upwards [hu.ae_eq_grad hv] with x hx
    simp only [w, H1Function.sub_grad, hx, sub_self, vecNormSq, vecDot,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have h := hP w
  rw [integral_congr_ae hg, integral_zero, mul_zero] at h
  have hi : Integrable (fun x => (w x - integralAverage U w) ^ 2) (volumeOn U) := by
    simpa only [H1Function.subAverage_apply, pow_two, IntegrableOn] using
      integrableOn_mul_of_memL2On w.subAverage.memL2 w.subAverage.memL2
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg
    (w x - integralAverage U w)) hi).mp
      (le_antisymm h (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [hzero] with x hx
  have hEq := sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  change u x - v x = integralAverage U w at hEq
  exact sub_eq_iff_eq_add'.mp hEq

/-- A weak solution on a bounded open convex domain is unique modulo constants. -/
theorem IsWeakSolution.ae_eq_add_const_on_boundedConvexDomain
    (hU : IsOpenBoundedConvexDomain U) {D : ℝ} (hD : 0 ≤ D)
    (hDiam : HasEuclideanDiameterLE U D) (hne : U.Nonempty)
    {u v : H1Function U} {f : Vec d → ℝ} {F : Vec d → Vec d}
    (hu : IsWeakSolution u f F) (hv : IsWeakSolution v f F) :
    u.toFun =ᵐ[volumeOn U] fun x => v x + integralAverage U (u - v).toFun :=
  hu.ae_eq_add_const_of_poincare hU.volume_lt_top
    (centeredPoincare_sq_on_boundedConvexDomain hU hDiam hD hne) hv

/-- The Neumann identity on a subdomain gives the ambient weak identity
for the zero-extended flux and source. With zero source this is the
solenoidality test used for the Neumann projection in section 10. -/
theorem IsWeakSolution.zeroExtension_identity
    {V : Set (Vec d)} (hU : IsOpen U) (hUV : U ⊆ V)
    {u : H1Function U} {f : Vec d → ℝ} {F : Vec d → Vec d}
    (hu : IsWeakSolution u f F) (v : H1Function V) :
    (∫ x in V, vecDot (U.indicator (fun y => u.grad y - F y) x) (v.grad x)) =
      ∫ x in V, U.indicator f x * v x := by
  let w := (v.toW1pFunction.restrict hU hUV).toH1Function
  have h := hu.2.2 w
  change (∫ x in U, vecDot (u.grad x) (v.grad x)) =
    (∫ x in U, f x * v x) + ∫ x in U, vecDot (F x) (v.grad x) at h
  have hLeft :
      (fun x => vecDot (U.indicator (fun y => u.grad y - F y) x) (v.grad x)) =
      U.indicator (fun x => vecDot (u.grad x) (v.grad x) - vecDot (F x) (v.grad x)) := by
    funext x
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx, vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    · simp only [Set.indicator_of_notMem hx, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hRight : (fun x => U.indicator f x * v x) =
      U.indicator (fun x => f x * v x) := by
    funext x
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, zero_mul]
  rw [hLeft, hRight, integral_indicator hU.measurableSet, integral_indicator hU.measurableSet,
    Measure.restrict_restrict_of_subset hUV]
  have hSplit := integral_sub (integrableOn_vecDot_of_memVectorL2On u.gradMemL2 w.gradMemL2)
    (integrableOn_vecDot_of_memVectorL2On hu.2.1 w.gradMemL2)
  change (∫ x in U, vecDot (u.grad x) (v.grad x) - vecDot (F x) (v.grad x)) =
    (∫ x in U, vecDot (u.grad x) (v.grad x)) -
      ∫ x in U, vecDot (F x) (v.grad x) at hSplit
  rw [hSplit]
  linarith only [h]

end

end IsotropicDrift.Foundations.Neumann
