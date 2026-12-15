/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.PatchCore.Dirichlet
import IsotropicDrift.Foundations.RoughDrift.WellPosed
import IsotropicDrift.Foundations.RoughDrift.Uniqueness
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace

/-!
# The Dirichlet problem `IsDirichletSolution` with zero data: existence and uniqueness

Lax–Milgram (Section 11) for the relation `IsDirichletSolution U A F 0 0 0 u Du` of
`Construction/UpdatePatch.lean`, on a bounded open set `U`, for a measurable bounded coercive
coefficient `A` and a flux `F ∈ L²(U)`; uniqueness up to almost-everywhere equality of the value
and the gradient.
-/

public section

open MeasureTheory PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)} {A : Vec d → Mat d} {F : Vec d → Vec d} {μ M : ℝ}

open Foundations RoughDrift in
/-- Existence for the zero-data Dirichlet problem (Section 11). -/
theorem exists_isDirichletSolution_zero (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hμ : 0 < μ) (hA : IsBoundedCoercive A U μ M)
    (hF : MemVectorL2On U F) :
    ∃ u Du, IsDirichletSolution U A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du := by
  obtain ⟨w, -, hw⟩ := PatchCore.exists_patch_dirichlet_solution hd hU hUB hμ hA F hF
  exact ⟨_, _, hw⟩

/-- A zero-data Dirichlet solution has an `H¹` representative of the same value and gradient. -/
theorem exists_h1_rep_of_isDirichletSolution {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsDirichletSolution U A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du) :
    ∃ v : H1Function U, v.toFun =ᵐ[volume.restrict U] u ∧ v.grad =ᵐ[volume.restrict U] Du := by
  obtain ⟨-, -, -, -, -, -, ⟨W, -, hWu, hWD⟩, -⟩ := h
  refine ⟨W.toH1Function, ?_, ?_⟩
  · filter_upwards [hWu] with x hx using by simpa using hx
  · filter_upwards [hWD] with x hx using by simpa using hx

open Foundations RoughDrift in
/-- A zero-data Dirichlet solution is a weak solution of the `H¹` problem with zero trace, for an
`H¹` representative of the same value and gradient. -/
private theorem exists_h1_of_isDirichletSolution (hU : IsOpen U) (hA : IsBoundedCoercive A U μ M)
    (hF : MemVectorL2On U F) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsDirichletSolution U A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du) :
    ∃ v : H1Function U, v.toFun =ᵐ[volume.restrict U] u ∧ v.grad =ᵐ[volume.restrict U] Du ∧
      SameTrace v (0 : H1Function U) ∧ IsWeakSol U A (fun _ => 0) (fun _ => 0)
        (fun x => -F x) v := by
  obtain ⟨-, -, -, -, -, -, ⟨W, hW, hWu, hWD⟩, htest⟩ := h
  have hu : W.toH1Function.toFun =ᵐ[volume.restrict U] u := by
    filter_upwards [hWu] with x hx using by simpa using hx
  have hD : W.toH1Function.grad =ᵐ[volume.restrict U] Du := by
    filter_upwards [hWD] with x hx using by simpa using hx
  refine ⟨W.toH1Function, hu, hD, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := H1Function.memH10_of_hasSupportedSmoothApproximation W.toH1Function hW
    have hg := grad_ae_eq_of_ae_eq hU W.toH1Function w.toH1Function
      (Filter.Eventually.of_forall fun x => (congrFun hw x).symm)
    refine ⟨w, Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · have := congrFun hw x
      simp at this ⊢
      exact this.symm
    · filter_upwards [hg] with x hx
      simpa [Zero.zero] using hx
  · intro φ
    obtain ⟨hi, -, he⟩ := htest φ
    have hflux := integrableOn_flux hA W.toH1Function φ
    have hFi := integrableOn_vecDot_of_memVectorL2On hF φ.toH1Function.gradMemL2
    have hDφ : ∀ᵐ x ∂volume.restrict U, vecDot (matVecMul (A x) (Du x) + F x) (φ.grad x) =
        vecDot (matVecMul (A x) (W.toH1Function.grad x)) (φ.toH1Function.grad x) +
          vecDot (F x) (φ.toH1Function.grad x) := by
      filter_upwards [hD] with x hx
      rw [← hx]
      simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hsum : (∫ x in U, vecDot (matVecMul (A x) (W.toH1Function.grad x))
        (φ.toH1Function.grad x)) + ∫ x in U, vecDot (F x) (φ.toH1Function.grad x) = 0 := by
      rw [← integral_add hflux hFi, ← integral_congr_ae hDφ]
      simpa using he
    refine ⟨hflux, by simp [vecDot], ?_⟩
    have hneg : ∫ x in U, vecDot (-F x) (φ.toH1Function.grad x) =
        -∫ x in U, vecDot (F x) (φ.toH1Function.grad x) := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [vecDot]
    have h0 : ∀ v : Vec d, vecDot (0 : Vec d) v = 0 := fun v => by simp [vecDot]
    change _ + (∫ x in U, vecDot (0 : Vec d) (W.toH1Function.grad x) * φ.toH1Function.toFun x) = _ + _
    simp only [h0, zero_mul, integral_zero, add_zero, zero_add]
    rw [hneg]
    linarith only [hsum]

open Foundations RoughDrift in
/-- Uniqueness for the zero-data Dirichlet problem, up to almost-everywhere equality of the value
and the gradient on `U` (Section 11). -/
theorem isDirichletSolution_zero_unique (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hμ : 0 < μ) (hA : IsBoundedCoercive A U μ M)
    (hAm : AEStronglyMeasurable A (volume.restrict U))
    (hF : MemVectorL2On U F) {u u' : Vec d → ℝ} {Du Du' : Vec d → Vec d}
    (h : IsDirichletSolution U A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (h' : IsDirichletSolution U A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u' Du') :
    u =ᵐ[volume.restrict U] u' ∧ Du =ᵐ[volume.restrict U] Du' := by
  obtain ⟨v, hv1, hv2, hvt, hvw⟩ := exists_h1_of_isDirichletSolution hU hA hF h
  obtain ⟨v', hv1', hv2', hvt', hvw'⟩ := exists_h1_of_isDirichletSolution hU hA hF h'
  have hbound := hA.bound
  have hcoer := hA.coercive
  obtain ⟨-, huniq⟩ := existsUnique_weakSol (c := A) (e := fun _ => 0) (M := M) (κ := μ) hd hU hUB
    hAm hμ hbound hcoer
    (fun i => by simp) (f := fun _ => 0) MemLp.zero (F := fun x => -F x)
    (fun i => (hF i).neg) (0 : H1Function U)
  obtain ⟨e1, e2⟩ := huniq v v' hvt hvw hvt' hvw'
  exact ⟨hv1.symm.trans (e1.trans hv1'), hv2.symm.trans (e2.trans hv2')⟩

end IsotropicDrift.Construction

end
