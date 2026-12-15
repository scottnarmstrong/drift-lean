/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Fredholm inversion of a coercive form plus a compact perturbation

Lax–Milgram and the Fredholm alternative as used in Lemma `l.rough`(i): primal injectivity
gives an invertible operator, hence solvability of both the primal and the adjoint problem.
-/

public section

open InnerProductSpace
open scoped RealInnerProductSpace

namespace IsotropicDrift.Foundations.RoughDrift

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem bijective_id_add_of_compact {K : V →L[ℝ] V}
    (hK : IsCompactOperator K) (h : Function.Injective (1 + K : V →L[ℝ] V)) :
    Function.Bijective (1 + K : V →L[ℝ] V) := by
  have he : ¬ Module.End.HasEigenvalue (K : Module.End ℝ V) (-1) := by
    intro hEig
    obtain ⟨x, hx⟩ := hEig.exists_hasEigenvector
    have hKx : K x = (-1 : ℝ) • x := hx.apply_eq_smul
    have hx0 : (1 + K : V →L[ℝ] V) x = (1 + K : V →L[ℝ] V) 0 := by
      simp only [add_apply, one_apply_eq_self, map_zero,
        hKx, neg_smul, one_smul, add_neg_cancel]
    exact (Module.End.hasEigenvector_iff.mp hx).2 (h hx0)
  have hres := (hK.hasEigenvalue_or_mem_resolventSet (by norm_num : (-1 : ℝ) ≠ 0)).resolve_left he
  rw [spectrum.mem_resolventSet_iff] at hres
  have hunit : IsUnit (1 + K : V →L[ℝ] V) := by
    have hEq : 1 + K = -(algebraMap ℝ (V →L[ℝ] V) (-1) - K) := by
      simp only [map_neg, map_one, neg_sub, sub_neg_eq_add, add_comm]
    rw [hEq, IsUnit.neg_iff]
    exact hres
  exact ContinuousLinearMap.isUnit_iff_bijective.mp hunit

/-- A coercive form plus a compact perturbation with trivial primal kernel is
represented by an invertible operator on the Hilbert space. -/
theorem exists_fredholm_equiv (P D : V →L[ℝ] V →L[ℝ] ℝ)
    (hP : IsCoercive P) (hD : IsCompactOperator D)
    (hker : ∀ v, (∀ w, (P + D) v w = 0) → v = 0) :
    ∃ A : V ≃L[ℝ] V, ∀ v w, ⟪A v, w⟫_ℝ = (P + D) v w := by
  let R := hP.continuousLinearEquivOfBilin
  let D₀ := continuousLinearMapOfBilin D
  let K := R.symm.toContinuousLinearMap.comp D₀
  let A := continuousLinearMapOfBilin (P + D)
  have hK : IsCompactOperator K := by
    have hD₀ : IsCompactOperator D₀ :=
      hD.clm_comp (toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact hD₀.clm_comp R.symm.toContinuousLinearMap
  have hA (v : V) : A v = R ((1 + K : V →L[ℝ] V) v) := by
    apply ext_inner_right ℝ
    intro w
    have hD₀ : ⟪D₀ v, w⟫_ℝ = D v w := continuousLinearMapOfBilin_apply D v w
    have hP₀ : ⟪R v, w⟫_ℝ = P v w := hP.continuousLinearEquivOfBilin_apply v w
    change ⟪continuousLinearMapOfBilin (P + D) v, w⟫_ℝ = _
    rw [continuousLinearMapOfBilin_apply]
    simp only [add_apply, one_apply_eq_self, map_add,
      K, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, inner_add_left, hD₀, hP₀]
  have hinj : Function.Injective (1 + K : V →L[ℝ] V) := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    intro w
    have hx : A x = A y := by rw [hA, hA, hxy]
    rw [← continuousLinearMapOfBilin_apply (P + D)]
    change ⟪A (x - y), w⟫_ℝ = 0
    rw [map_sub, hx, sub_self, inner_zero_left]
  have hb := bijective_id_add_of_compact hK hinj
  have hbij : Function.Bijective A := by
    have he : (A : V → V) = R ∘ (1 + K : V →L[ℝ] V) := funext hA
    rw [he]
    exact R.bijective.comp hb
  refine ⟨ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), ?_⟩
  intro v w
  rw [ContinuousLinearEquiv.coeFn_ofBijective]
  exact continuousLinearMapOfBilin_apply (P + D) v w

/-- An invertible Hilbert operator represents every prescribed primal dual load. -/
theorem exists_of_fredholm_primal (A : V ≃L[ℝ] V) (F : V →L[ℝ] ℝ) :
    ∃ u : V, ∀ v, ⟪A u, v⟫_ℝ = F v := by
  refine ⟨A.symm ((toDual ℝ V).symm F), fun v => ?_⟩
  rw [A.apply_symm_apply, toDual_symm_apply]

/-- An invertible Hilbert operator represents every prescribed adjoint dual load. -/
theorem exists_of_fredholm_adjoint (A : V ≃L[ℝ] V) (F : V →L[ℝ] ℝ) :
    ∃ u : V, ∀ v, ⟪A v, u⟫_ℝ = F v := by
  refine ⟨(toDual ℝ V).symm (F.comp A.symm.toContinuousLinearMap), fun v => ?_⟩
  rw [real_inner_comm, toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, A.symm_apply_apply]

end

end IsotropicDrift.Foundations.RoughDrift
