/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Cube
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The inner boundary cutoff on the comparison cube

The paper, Section 15.
-/

public section

open Set PDE PDE.Ch4Infra

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

private theorem infDist_frontier_eq_infDist_compl {U : Set (Vec d)} (hU : IsOpen U)
    (hUn : U ≠ univ) {x : Vec d} (hx : x ∈ U) :
    Metric.infDist x (frontier U) = Metric.infDist x Uᶜ := by
  obtain ⟨y, hy, he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hUn
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hy).trans_eq he.symm) ?_
  apply Metric.infDist_le_infDist_of_subset _ ⟨y, hy⟩
  rw [hU.frontier_eq]
  exact fun _ hb => hb.2

/-- The printed inner ramp has a globally bounded Lipschitz extension with Euclidean
slope at most the reciprocal width. Its support inside the cube is compactly contained.
The cutoff is zero through depth l and equals one from depth 2l onward. -/
theorem exists_dirichlet_boundary_cutoff [Nonempty (Fin d)] (z : Vec d)
    {R l : ℝ} (hl : 0 < l) :
    let U := cube z R
    let E := {x ∈ U | l < Metric.infDist x (frontier U)}
    ∃ (ξ : Vec d → ℝ) (K : Set (Vec d)), MeasurableSet E ∧ IsCompact K ∧ K ⊆ U ∧
      EucLip l⁻¹ ξ ∧ (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) ∧
      (∀ x ∈ U, ξ x = min 1 (max 0 (Metric.infDist x (frontier U) / l - 1))) ∧
      (∀ x ∈ U, x ∉ E → ξ x = 0) ∧ (∀ x ∈ U, x ∉ K → ξ x = 0) ∧
      (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ l⁻¹) ∧
      (∀ x ∈ U, 2 * l ≤ Metric.infDist x (frontier U) →
        ξ x = 1 ∧ classicalGradient ξ x = 0) := by
  intro U E
  let f : Vec d → ℝ := fun x => Metric.infDist x Uᶜ
  let ξ : Vec d → ℝ := fun x => min 1 (max 0 (f x / l - 1))
  let K := {x | l ≤ f x}
  have hU := PoincareForms.isOpen_cube z R
  have hUb := (PoincareForms.isOpenBoundedConvexDomain_cube z R).isBoundedDomain.isBounded
  have hUn : U ≠ univ := by
    intro heq
    let i : Fin d := Classical.choice inferInstance
    have h := (show (fun j => z j + R / 2) ∈ U by rw [heq]; exact mem_univ _) i (mem_univ _)
    exact (lt_irrefl _ h.2)
  have hf : EucLip 1 f := EucLip.of_norm zero_le_one fun x y => by
    have h := (Metric.lipschitz_infDist_pt (s := Uᶜ)).dist_le_mul x y
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one] using h
  have hξ : EucLip l⁻¹ ξ := by
    have h := ((EucLip.smul l⁻¹ hf).sub (EucLip.const (d := d) 1))
    have h' := (EucLip.const (d := d) 1).min ((EucLip.const (d := d) 0).max h)
    simpa only [ξ, smul_eq_mul, inv_mul_eq_div, abs_of_nonneg (inv_nonneg.mpr hl.le),
      mul_one, add_zero, zero_add, max_eq_right (inv_nonneg.mpr hl.le)] using h'
  have hKU : K ⊆ U := by
    intro x hx
    by_contra h
    have he := Metric.infDist_zero_of_mem (show x ∈ Uᶜ from h)
    exact (not_le_of_gt hl) (he ▸ (show l ≤ Metric.infDist x Uᶜ from hx))
  have hK : IsCompact K := hUb.isCompact_closure.of_isClosed_subset
    (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)) (hKU.trans subset_closure)
  have hξ0 (x : Vec d) (hx : f x ≤ l) : ξ x = 0 := by
    have h : f x / l - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hl).mpr hx)
    simp only [ξ, max_eq_left h, min_eq_right zero_le_one]
  have hξv (x : Vec d) : 0 ≤ ξ x ∧ ξ x ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  refine ⟨ξ, K, hU.measurableSet.inter
    (isOpen_lt continuous_const (Metric.continuous_infDist_pt (frontier U))).measurableSet,
    hK, hKU, hξ, hξv, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [ξ, f]
    rw [infDist_frontier_eq_infDist_compl hU hUn hx]
  · intro x hx hnx
    apply hξ0
    rw [show f x = Metric.infDist x (frontier U) from (infDist_frontier_eq_infDist_compl hU hUn hx).symm]
    exact le_of_not_gt fun h => hnx ⟨hx, h⟩
  · exact fun x _ hx => hξ0 x (le_of_not_ge hx)
  · intro x
    by_cases hx : DifferentiableAt ℝ ξ x
    · exact hξ.vecEuclideanNorm_classicalGradient_le (inv_nonneg.mpr hl.le) hx
    · have he : classicalGradient ξ x = 0 := by
        funext i
        rw [classicalGradient_apply, fderiv_zero_of_not_differentiableAt hx]
        rfl
      rw [he, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact inv_nonneg.mpr hl.le
  · intro x hx hdist
    have hf2 : 2 * l ≤ f x := hdist.trans_eq (infDist_frontier_eq_infDist_compl hU hUn hx)
    have hdiv : 2 ≤ f x / l := (le_div_iff₀ hl).mpr hf2
    have h1 : 1 ≤ f x / l - 1 := by linarith only [hdiv]
    have he : ξ x = 1 := min_eq_left (h1.trans (le_max_right _ _))
    refine ⟨he, ?_⟩
    have hmax : IsLocalMax ξ x := Filter.Eventually.of_forall fun y => he ▸ (hξv y).2
    funext i
    rw [classicalGradient_apply, hmax.fderiv_eq_zero]
    rfl

end IsotropicDrift.Foundations.DirichletCore
