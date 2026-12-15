/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.PatchCore.Dirichlet
public import IsotropicDrift.Foundations.RoughDrift.Principal

/-!
# Uniqueness of the zero-trace solution

Any two representative-level solutions of the Dirichlet relation of Section 11
agree almost everywhere together with their gradients. This identifies the solution `d_F` inside
`IsPatchOut` with the solution constructed by Lax–Milgram.
-/

public section

open MeasureTheory InnerProductSpace
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE RoughDrift

variable {d : ℕ} {U : Set (Vec d)} {a : Vec d → Mat d} {μ M : ℝ}

/-- A representative-level zero-trace solution is a zero-boundary Sobolev function. -/
theorem patch_h10_of_dirichlet_solution {F : Vec d → Vec d} {u : Vec d → ℝ}
    {Du : Vec d → Vec d}
    (h : IsDirichletSolution U a F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du) :
    ∃ w : H10Function U, w.toFun =ᵐ[volume.restrict U] u ∧
      w.grad =ᵐ[volume.restrict U] Du := by
  obtain ⟨q, ⟨happrox⟩, hq1, hq2⟩ := h.2.2.2.2.2.2.1
  exact ⟨q.toH1Function.toH10Function happrox, hq1.trans (ae_of_all _ fun x => sub_zero _),
    hq2.trans (ae_of_all _ fun x => sub_zero _)⟩

/-- A zero-boundary function whose weak equation holds against all zero-boundary tests
solves the graph equation. -/
theorem patch_graph_equation_of_weak (hU : IsOpen U) {μ M : ℝ}
    (ha : IsBoundedCoercive a U μ M) {F : Vec d → Vec d} (hF : MemVectorL2On U F)
    (w : H10Function U)
    (hw : ∀ φ : H10Function U, ∫ x in U, vecDot (matVecMul (a x) (w.grad x) + F x)
      (φ.grad x) = 0) (v : Rellich.H10HilbertGraph hU) :
    principalForm hU ha (toH10HilbertGraph hU w) v =
      -fluxIntoDual hU hF.toHilbertVectorLp v := by
  obtain ⟨φ, rfl⟩ := exists_toH10HilbertGraph hU v
  have h := hw φ
  rw [principalForm, ContinuousLinearMap.comp_apply, h10Gradient_toH10HilbertGraph,
    principalIntoDual_apply, fluxIntoDual_apply]
  have haI := integrableOn_vecDot_of_memVectorL2On
    (ha.memVectorL2On_matVecMul w.toH1Function.gradMemL2) φ.toH1Function.gradMemL2
  have hFI := integrableOn_vecDot_of_memVectorL2On hF φ.toH1Function.gradMemL2
  have he : (fun x => vecDot (matVecMul (a x) (w.grad x) + F x) (φ.grad x)) =
      fun x => vecDot (matVecMul (a x) (w.grad x)) (φ.grad x) + vecDot (F x) (φ.grad x) := by
    funext x
    simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [he, integral_add haI hFI] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Two representative-level zero-trace solutions of the same equation agree almost
everywhere, with their gradients. -/
theorem patch_dirichlet_unique (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    (hμ : 0 < μ) (ha : IsBoundedCoercive a U μ M) {F : Vec d → Vec d} (hF : MemVectorL2On U F)
    {u u' : Vec d → ℝ} {Du Du' : Vec d → Vec d}
    (h : IsDirichletSolution U a F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (h' : IsDirichletSolution U a F (fun _ => 0) (fun _ => 0) (fun _ => 0) u' Du') :
    u =ᵐ[volume.restrict U] u' ∧ Du =ᵐ[volume.restrict U] Du' := by
  have key : ∀ {u : Vec d → ℝ} {Du : Vec d → Vec d},
      IsDirichletSolution U a F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du →
      ∃ w : H10Function U, w.toFun =ᵐ[volume.restrict U] u ∧ w.grad =ᵐ[volume.restrict U] Du ∧
        toH10HilbertGraph hU w = patchDirichletGraph hd hU hUB hμ ha hF.toHilbertVectorLp := by
    intro u Du h
    obtain ⟨w, hw1, hw2⟩ := patch_h10_of_dirichlet_solution h
    refine ⟨w, hw1, hw2, ?_⟩
    refine (eq_patchDirichletGraph_iff hd hU hUB hμ ha hF.toHilbertVectorLp _).mpr fun v => ?_
    refine patch_graph_equation_of_weak hU ha hF w (fun φ => ?_) v
    have h7 := (h.2.2.2.2.2.2.2 φ).2.2
    simp only [zero_mul, integral_zero] at h7
    rw [← h7]
    apply integral_congr_ae
    filter_upwards [hw2] with x hx
    rw [hx]
  obtain ⟨w, hw1, hw2, hwg⟩ := key h
  obtain ⟨w', hw1', hw2', hwg'⟩ := key h'
  have hg : toH10HilbertGraph hU w = toH10HilbertGraph hU w' := hwg.trans hwg'.symm
  have hv := congrArg (h10Value hU) hg
  have hgr := congrArg (h10Gradient hU) hg
  rw [h10Value_toH10HilbertGraph, h10Value_toH10HilbertGraph] at hv
  rw [h10Gradient_toH10HilbertGraph, h10Gradient_toH10HilbertGraph] at hgr
  refine ⟨hw1.symm.trans ((MemLp.toLp_eq_toLp_iff w.toH1Function.memL2
    w'.toH1Function.memL2).mp hv |>.trans hw1'), ?_⟩
  have hcoord : ∀ i : Fin d, (fun x => w.grad x i) =ᵐ[volume.restrict U] fun x => w'.grad x i := by
    intro i
    have e1 := w.toH1Function.gradMemL2.coeFn_toHilbertVectorLp_apply i
    have e2 := w'.toH1Function.gradMemL2.coeFn_toHilbertVectorLp_apply i
    have e3 : (fun x => w.toH1Function.gradMemL2.toHilbertVectorLp x i) =ᵐ[volume.restrict U]
        fun x => w'.toH1Function.gradMemL2.toHilbertVectorLp x i := by
      rw [hgr]
    exact e1.symm.trans (e3.trans e2)
  have hall : ∀ᵐ x ∂volume.restrict U, ∀ i : Fin d, w.grad x i = w'.grad x i :=
    ae_all_iff.mpr hcoord
  have hall' : w.grad =ᵐ[volume.restrict U] w'.grad :=
    hall.mono fun x hx => funext hx
  exact hw2.symm.trans (hall'.trans hw2')

end IsotropicDrift.Foundations.PatchCore
