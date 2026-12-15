/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.PatchCore.Restriction
import IsotropicDrift.Foundations.RoughDrift.Uniqueness
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.Ch4.Compact
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-!
# The difference of two trials on a common ball

Section 11: for two trials `φ_{z'}, φ_{z₀}` of the same substep (same coefficient
`A` and same load `F`), solving the equation in `B_{6S}(z')`, `B_{6S}(z₀)`, the difference
`u = φ_{z'} - φ_{z₀}`, restricted to an open set `V` inside both balls, is an `H¹(V)` function
solving the homogeneous equation `∇·(A ∇u) = 0` in `V` (weakly, against `H¹₀(V)`).
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- **Restriction of two trials to `V` and their difference** (Section 11). -/
theorem ovSup_trial_difference {B₁ B₂ V : Set (Vec d)} (hB₁ : IsOpen B₁) (hB₂ : IsOpen B₂)
    (hV : IsOpen V) (hV1 : V ⊆ B₁) (hV2 : V ⊆ B₂) {A : Vec d → Mat d} {F : Vec d → Vec d}
    {μ M : ℝ} (hA : IsBoundedCoercive A V μ M) (hF : MemVectorL2On V F)
    {φ₁ φ₂ : Vec d → ℝ} {dφ₁ dφ₂ : Vec d → Vec d}
    (h₁ : IsDirichletSolution B₁ A F (fun _ => 0) (fun _ => 0) (fun _ => 0) φ₁ dφ₁)
    (h₂ : IsDirichletSolution B₂ A F (fun _ => 0) (fun _ => 0) (fun _ => 0) φ₂ dφ₂) :
    ∃ u : H1Function V, u.toFun = (fun x => φ₁ x - φ₂ x) ∧ u.grad = (fun x => dφ₁ x - dφ₂ x) ∧
      ∀ ψ : H10Function V,
        ∫ x in V, vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) = 0 := by
  obtain ⟨-, -, -, hu₁, hDu₁, hwu₁, -⟩ := id h₁
  obtain ⟨-, -, -, hu₂, hDu₂, hwu₂, -⟩ := id h₂
  let G₁ : H1Function B₁ := ⟨φ₁, dφ₁, hu₁, hDu₁, hwu₁⟩
  let G₂ : H1Function B₂ := ⟨φ₂, dφ₂, hu₂, hDu₂, hwu₂⟩
  let u : H1Function V := G₁.restrict hV hV1 - G₂.restrict hV hV2
  refine ⟨u, rfl, rfl, fun ψ => ?_⟩
  have e₁ := Foundations.PatchCore.patch_dirichlet_pairing_restrict hB₁ hV hV1 h₁ ψ
  have e₂ := Foundations.PatchCore.patch_dirichlet_pairing_restrict hB₂ hV hV2 h₂ ψ
  have hψ : MemVectorL2On V ψ.grad := ψ.toH1Function.gradMemL2
  have I₁ : IntegrableOn (fun x => vecDot (matVecMul (A x) (dφ₁ x)) (ψ.grad x)) V :=
    integrableOn_vecDot_of_memVectorL2On
    (hA.memVectorL2On_matVecMul (G₁.restrict hV hV1).gradMemL2) hψ
  have I₂ : IntegrableOn (fun x => vecDot (matVecMul (A x) (dφ₂ x)) (ψ.grad x)) V :=
    integrableOn_vecDot_of_memVectorL2On
    (hA.memVectorL2On_matVecMul (G₂.restrict hV hV2).gradMemL2) hψ
  have IF := integrableOn_vecDot_of_memVectorL2On hF hψ
  have hsplit (D : Vec d → Vec d) (x : Vec d) :
      vecDot (matVecMul (A x) (D x) + F x) (ψ.grad x) =
        vecDot (matVecMul (A x) (D x)) (ψ.grad x) + vecDot (F x) (ψ.grad x) := by
    simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  simp only [hsplit] at e₁ e₂
  rw [integral_add I₁ IF] at e₁
  rw [integral_add I₂ IF] at e₂
  have hsub (x : Vec d) :
      vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) =
        vecDot (matVecMul (A x) (dφ₁ x)) (ψ.grad x) -
          vecDot (matVecMul (A x) (dφ₂ x)) (ψ.grad x) := by
    show vecDot (matVecMul (A x) (dφ₁ x - dφ₂ x)) (ψ.grad x) = _
    have : matVecMul (A x) (dφ₁ x - dφ₂ x) =
        matVecMul (A x) (dφ₁ x) - matVecMul (A x) (dφ₂ x) := by
      change (A x).mulVec (dφ₁ x - dφ₂ x) = (A x).mulVec (dφ₁ x) - (A x).mulVec (dφ₂ x)
      rw [Matrix.mulVec_sub]
    rw [this]
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp only [hsub]
  rw [integral_sub I₁ I₂]
  linarith only [e₁, e₂]

/-- A weak solution in `V` restricts to a weak solution in every open `W ⊆ V` (test functions are
extended by zero). -/
theorem ovSup_restrict_solution {V W : Set (Vec d)} (hV : IsOpen V) (hW : IsOpen W)
    (hWV : W ⊆ V) {A : Vec d → Mat d} (u : H1Function V)
    (hsol : ∀ ψ : H10Function V,
      ∫ x in V, vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) = 0) (ψ : H10Function W) :
    ∫ x in W, vecDot (matVecMul (A x) ((u.restrict hW hWV).grad x)) (ψ.grad x) = 0 := by
  have he := hsol (ψ.zeroExtend hV hW hWV)
  rw [H10Function.zeroExtend_grad] at he
  have hind : (fun x => vecDot (matVecMul (A x) (u.grad x)) (W.indicator ψ.grad x)) =
      W.indicator (fun x => vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x)) := by
    funext x
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rw [hind, integral_indicator hW.measurableSet, Measure.restrict_restrict_of_subset hWV] at he
  exact he

/-- An `H¹` weak solution of `∇·(A ∇u) = 0` in `V` is a Dirichlet solution with itself as the
datum (the input form of the library Caccioppoli estimate). -/
theorem ovSup_isDirichletSolution_of_h1 {V : Set (Vec d)} (hV : IsOpen V) {A : Vec d → Mat d}
    {μ M : ℝ} (hA : IsBoundedCoercive A V μ M) (u : H1Function V)
    (hsol : ∀ ψ : H10Function V,
      ∫ x in V, vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) = 0) :
    IsDirichletSolution V A (fun _ => 0) (fun _ => 0) u.toFun u.grad u.toFun u.grad := by
  let z : H10Function V := PDE.Ch4Infra.toH10OfCompact hV (0 : H1Function V)
    (K := ∅) (empty_subset _) isCompact_empty (fun _ _ _ => rfl)
  refine ⟨u.memL2, u.gradMemL2, u.hasWeakGradient, u.memL2, u.gradMemL2, u.hasWeakGradient,
    ?_, fun ψ => ?_⟩
  · refine ⟨(PDE.Ch4Infra.h10Sub z z).toH1Function.toW1pFunction,
      (PDE.Ch4Infra.h10Sub z z).hasSupportedSmoothApproximation, ?_, ?_⟩
    · refine Filter.Eventually.of_forall fun x => ?_
      show z.toH1Function.toFun x - z.toH1Function.toFun x = u.toFun x - u.toFun x
      rw [sub_self, sub_self]
    · refine Filter.Eventually.of_forall fun x => ?_
      show z.toH1Function.grad x - z.toH1Function.grad x = u.grad x - u.grad x
      rw [sub_self, sub_self]
  · have h0 : ∀ r : Vec d, vecDot ((0 : Vec d)) r = 0 := fun r => by
      simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    have e : (fun x => vecDot (matVecMul (A x) (u.grad x) + (0 : Vec d)) (ψ.toH1Function.grad x)) =
        fun x => vecDot (matVecMul (A x) (u.grad x)) (ψ.toH1Function.grad x) := by
      funext x
      rw [add_zero]
    refine ⟨?_, by simp only [zero_mul]; exact integrable_zero _ _ _, ?_⟩
    · rw [e]
      exact integrableOn_flux hA u ψ
    · rw [e, hsol ψ]
      simp

end IsotropicDrift.UpdateOverlap

end
