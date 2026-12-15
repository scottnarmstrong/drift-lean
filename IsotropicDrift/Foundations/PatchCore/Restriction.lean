/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.PDE.WeakDivergenceForm
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# Restricting the patch equation to balls

The applications of l.rough(ii) and t.gradient(i),(ii) in Section 11
test the Dirichlet solution on smaller open sets.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE RoughDrift

variable {d : ℕ} {B W : Set (Vec d)} {A : Vec d → Mat d} {F : Vec d → Vec d}

/-- A test on a smaller open set can be used in the Dirichlet equation
of Section 11 by zero extension, as in Section 11. -/
theorem patch_dirichlet_pairing_restrict (hB : IsOpen B) (hW : IsOpen W) (hWB : W ⊆ B)
    {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (φ : H10Function W) :
    (∫ x in W, vecDot (matVecMul (A x) (Du x) + F x) (φ.grad x)) = 0 := by
  have he := (hu.2.2.2.2.2.2.2 (φ.zeroExtend hB hW hWB)).2.2
  rw [H10Function.zeroExtend_grad] at he
  have hind :
      (fun x => vecDot (matVecMul (A x) (Du x) + F x) (W.indicator φ.grad x)) =
        W.indicator (fun x => vecDot (matVecMul (A x) (Du x) + F x) (φ.grad x)) := by
    funext x
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rw [hind, integral_indicator hW.measurableSet, Measure.restrict_restrict_of_subset hWB] at he
  simpa only [zero_mul, integral_zero] using he

/-- Smooth weak formulation on a smaller open set for the use of
l.rough(ii) at Section 11. -/
theorem patch_dirichlet_weak_restrict (hB : IsOpen B) (hW : IsOpen W) (hWB : W ⊆ B)
    {μ M : ℝ} (hA : IsBoundedCoercive A B μ M) (hF : MemVectorL2On B F)
    (u : H10Function B)
    (hu : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u u.grad) :
    IsWeakDivergenceFormSolutionOn A W (u.toH1Function.restrict hW hWB) 0 F := by
  let v := u.toH1Function.restrict hW hWB
  have hM : volume.restrict W ≤ volume.restrict B := Measure.restrict_mono_set _ hWB
  have hFlux : MemVectorL2On W (fun x => matVecMul (A x) (v.grad x)) := fun i =>
    (hA.memVectorL2On_matVecMul u.toH1Function.gradMemL2 i).mono_measure hM
  have hFw : MemVectorL2On W F := fun i => (hF i).mono_measure hM
  refine IsWeakDivergenceFormL2SolutionOn.toIsWeakDivergenceFormSolutionOn
    ⟨⟨hFlux, MemLp.zero, hFw⟩, ?_⟩
  intro ψ
  let φ := H10Function.ofContDiff hW ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset
  have he := patch_dirichlet_pairing_restrict hB hW hWB hu φ
  have hsplit (x : Vec d) :
      vecDot (matVecMul (A x) (u.grad x) + F x) (ψ.grad x) =
        vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) + vecDot (F x) (ψ.grad x) := by
    simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hgrad : MemVectorL2On W ψ.grad := φ.toH1Function.gradMemL2
  have hI : IntegrableOn (fun x => vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x)) W :=
    integrableOn_vecDot_of_memVectorL2On hFlux hgrad
  have hFI := integrableOn_vecDot_of_memVectorL2On hFw hgrad
  change (∫ x in W, vecDot (matVecMul (A x) (u.grad x) + F x) (ψ.grad x)) = 0 at he
  simp only [hsplit] at he
  rw [integral_add hI hFI] at he
  simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub]
  exact eq_neg_of_add_eq_zero_left he

end IsotropicDrift.Foundations.PatchCore
