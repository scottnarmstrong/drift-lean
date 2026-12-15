/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Energy
import Mathlib.Analysis.Normed.Operator.Extend
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Neumann flux from a bounded gradient functional

The energy trial in Section 12 of an earlier version, uses the current
through its pairing with all Sobolev gradients. Riesz representation on
the closure of the gradient range gives the least-energy current from
a bound in the gradient seminorm.
-/

public section

open PDE MeasureTheory Set Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

private theorem exists_inner_rep_on_closure
    {X H : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : X →ₗ[ℝ] H) (L : X →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ x, ‖L x‖ ≤ C * ‖T x‖) :
    ∃ w : H, w ∈ (LinearMap.range T).topologicalClosure ∧ ‖w‖ ≤ C ∧
      ∀ x, inner ℝ w (T x) = L x := by
  let S := (LinearMap.range T).topologicalClosure
  let : CompleteSpace S := (LinearMap.range T).isClosed_topologicalClosure.completeSpace_coe
  let e : X →ₗ[ℝ] S :=
    T.codRestrict S fun x => subset_closure (LinearMap.mem_range_self T x)
  have hei : ∀ x, (e x : H) = T x := fun _ => rfl
  have hed : DenseRange e := by
    intro z
    apply closure_subtype.mpr
    have hr : Set.image Subtype.val (Set.range e) = Set.range T := by
      rw [← Set.range_comp]
      rfl
    rw [hr]
    exact z.2
  have heb (x : X) : ‖L x‖ ≤ C * ‖e x‖ := by
    change ‖L x‖ ≤ C * ‖(e x : H)‖
    rw [hei]
    exact hL x
  let l := L.extendOfNorm e
  let w := (InnerProductSpace.toDual ℝ S).symm l
  have hw : ‖w‖ ≤ C := by
    change ‖(InnerProductSpace.toDual ℝ S).symm l‖ ≤ C
    rw [(InnerProductSpace.toDual ℝ S).symm.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hed hC heb
  refine ⟨w, w.2, hw, fun x => ?_⟩
  rw [← hei x]
  change inner ℝ w (e x) = L x
  rw [show inner ℝ w (e x) = l (e x) from InnerProductSpace.toDual_symm_apply]
  exact LinearMap.extendOfNorm_eq hed ⟨C, heb⟩ x

variable {d : ℕ} {U : Set (Vec d)}

private theorem scalar_pairing_graph {f : Vec d → ℝ} (hf : MemL2On U f) (v : H1Function U) :
    inner ℝ (hf.toLp f) v.toW1pFunction.toW1pGraph.1.1 = ∫ x in U, f x * v x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, v.toW1pFunction.coeFn_toW1pGraph_fst] with x hx hy
  simp only [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
  rfl

/-- A scalar source bounded in the gradient seminorm has a zero-normal
flux in the closure of the Sobolev gradient range, with the same energy
bound and the full pairing against H¹ tests. -/
theorem exists_flux_of_bounded_scalar_pairing {f : Vec d → ℝ} (hf : MemL2On U f)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : H1Function U, |∫ x in U, f x * v x| ≤
      C * Real.sqrt (∫ x in U, vecNormSq (v.grad x))) :
    ∃ w : Vec d → Vec d, ∃ hw : GradMemLpOn U 2 w,
      hw.toHilbertVectorLp ∈ (LinearMap.range
        (h1GradientCLM (U := U)).toLinearMap).topologicalClosure ∧
      Real.sqrt (∫ x in U, vecNormSq (w x)) ≤ C ∧
      ∀ v : H1Function U, (∫ x in U, vecDot (w x) (v.grad x)) = ∫ x in U, f x * v x := by
  let T := (h1GradientCLM (U := U)).toLinearMap
  let L : H1Graph U →ₗ[ℝ] ℝ :=
    (innerSL ℝ (hf.toLp f)).toLinearMap.comp ((LinearMap.fst ℝ
      (ScalarLp U 2) (HilbertVectorLp U 2)).comp (weakGradientGraph U 2).toSubmodule.subtype)
  have hL (v : H1Graph U) : L v = ∫ x in U, f x * v.toH1Function x := by
    rw [← scalar_pairing_graph hf v.toH1Function, H1Graph.toW1pGraph_toH1Function]
    rfl
  have hbound (v : H1Graph U) : ‖L v‖ ≤ C * ‖T v‖ := by
    have hv := h v.toH1Function
    rw [v.toH1Function.setIntegral_vecNormSq_grad_eq_norm_sq,
      H1Graph.toW1pGraph_toH1Function, Real.sqrt_sq (norm_nonneg _)] at hv
    rw [hL, Real.norm_eq_abs]
    exact hv
  obtain ⟨q, hq, hqC, heq⟩ := exists_inner_rep_on_closure T L hC hbound
  let w : Vec d → Vec d := fun x => (q x).toVec
  have hqrep : toHilbertVecField w = ⇑q := by
    funext x
    exact Vec.toHilbertVec_toVec (q x)
  have hw : GradMemLpOn U 2 w := by
    apply gradMemLpOn_iff_memLp_toHilbertVecField.mpr
    rw [hqrep]
    exact Lp.memLp q
  have hEqLp : hw.toHilbertVectorLp = q :=
    Lp.ext (by rw [← hqrep]; exact hw.coeFn_toHilbertVectorLp)
  refine ⟨w, hw, hEqLp ▸ ?_, ?_, ?_⟩
  · exact hq
  · rw [setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp hw, hEqLp,
      Real.sqrt_sq (norm_nonneg _)]
    exact hqC
  · intro v
    have hr := heq v.toW1pFunction.toW1pGraph
    rw [← scalar_pairing_graph hf v]
    rw [setIntegral_vecDot_eq_inner_of_ae_eq q (T v.toW1pFunction.toW1pGraph) w v.grad
      (Filter.EventuallyEq.of_eq hqrep.symm) v.toW1pFunction.coeFn_toW1pGraph_snd]
    exact hr

/-- Closedness of the gradient range recovers a Sobolev potential for
any field in its closure. -/
theorem exists_h1_gradient_of_isClosed_range {w : Vec d → Vec d}
    (hw : GradMemLpOn U 2 w)
    (hU : IsClosed ((LinearMap.range (h1GradientCLM (U := U)).toLinearMap) :
      Set (HilbertVectorLp U 2)))
    (h : hw.toHilbertVectorLp ∈ (LinearMap.range
      (h1GradientCLM (U := U)).toLinearMap).topologicalClosure) :
    ∃ u : H1Function U, u.grad =ᵐ[volumeOn U] w := by
  have h' : hw.toHilbertVectorLp ∈ LinearMap.range (h1GradientCLM (U := U)).toLinearMap :=
    by
      change hw.toHilbertVectorLp ∈ closure
        ((LinearMap.range (h1GradientCLM (U := U)).toLinearMap) : Set (HilbertVectorLp U 2)) at h
      rwa [hU.closure_eq] at h
  obtain ⟨v, hv⟩ := h'
  let u := v.toH1Function
  have huv : u.toW1pFunction.toW1pGraph = v :=
    H1Graph.toW1pGraph_toH1Function v
  have hm : v.1.2 = hw.toHilbertVectorLp := hv
  have he := u.toW1pFunction.coeFn_toW1pGraph_snd
  rw [huv, hm] at he
  refine ⟨u, ?_⟩
  filter_upwards [he, hw.coeFn_toHilbertVectorLp] with x hx hy
  exact congrArg HilbertVec.toVec (hx.symm.trans hy)

end IsotropicDrift.Foundations.Neumann
