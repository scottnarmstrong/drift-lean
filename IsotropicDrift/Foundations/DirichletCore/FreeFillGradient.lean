/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.Basic
import IsotropicDrift.Foundations.DirichletCore.FreeFill
import IsotropicDrift.Foundations.DirichletCore.CutFillTrace
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Gradient of the reflected lift on the comparison cube

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}

/-- The gradient of the fixed lift vanishes on the plateaux and its
unnormalized norm is bounded by the reflected gradient times the depth
factor, as in Section 15. -/
theorem exists_h1_freeFill_gradient_le (hH : IsAdmissibleHierarchy p.S n H)
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (z : Vec d) {R : ℝ} (hR : 0 < R)
    (g : H1Function (cube z R)) (gref : H1Function (cube z (3 * R)))
    (href : EqOn gref.toFun (g.toFun ∘ foldCube z R) (cube z (3 * R)))
    (hfix : EqOn gref.toFun g.toFun (cube z R))
    (hlocal : (⋃ x ∈ fillBalls H 3.6 ∩ cube z R, connectedComponentIn (fillBalls H 3.6) x) ⊆
      cube z (3 * R))
    {M : ℝ} (hM : 1 ≤ M) (hκ : κ.C ^ (n + 1) ≤ M) :
    let U := cube z R
    ∃ G : H1Function U, G.toFun = freeFill kit H z R g.toFun ∧
      (∀ᵐ x ∂volume.restrict (U ∩ fillBalls H 3.20), G.grad x = 0) ∧
      vecLpNorm 2 U G.grad ≤ ENNReal.ofReal (2 * M) * vecLpNorm 2 (cube z (3 * R)) gref.grad := by
  classical
  intro U
  let W := cube z (3 * R)
  let A := ⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x
  let I := labelsInside H 3.6 A
  obtain ⟨G, DΦ, hG, hDG, _, hzero, hΦ⟩ :=
    exists_h1_freeFill hH hfill hstanding z hR g gref href hfix hlocal
  have hWin : IsFillWindow U := ⟨PoincareForms.isOpen_cube z R, Or.inl ⟨z, R, hR, rfl⟩⟩
  have hAb := (PoincareForms.isOpenBoundedConvexDomain_cube z (3 * R)).isBoundedDomain.isBounded.subset hlocal
  obtain ⟨_, hA, _⟩ := fill_window_geometry hH hAb hWin
  have hUW : U ⊆ W := cube_subset_triple z hR
  let F := fun x => vecEuclideanNorm (DΦ x)
  let E := fun x => vecEuclideanNorm (gref.grad x)
  have hp : ∀ᵐ x ∂volume.restrict U,
      ‖vecEuclideanNorm (G.grad x)‖ ≤ A.indicator F x + E x := by
    filter_upwards [hDG] with x hx
    rw [hx, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    by_cases h : x ∈ A
    · rw [indicator_of_mem h, ite_eq_left h]
      exact le_add_of_nonneg_right (vecEuclideanNorm_nonneg _)
    · rw [indicator_of_notMem h, ite_eq_right h, zero_add]
  have hΦnorm (Y : Set (Vec d)) (hY : Y ⊆ W) :
      eLpNorm E 2 (volume.restrict Y) ≤ vecLpNorm 2 W gref.grad :=
    eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hY)
  have hi : eLpNorm (A.indicator F) 2 (volume.restrict U) ≤ vecLpNorm 2 A DΦ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hA.measurableSet,
      Measure.restrict_restrict hA.measurableSet]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume inter_subset_left)
  refine ⟨G, hG, hzero, ?_⟩
  refine (eLpNorm_mono_ae_real G.gradMemL2.memLp_vecEuclideanNorm.aestronglyMeasurable hp).trans
    ((eLpNorm_add_le (f := A.indicator F) (g := E) (by norm_num)).trans ?_)
  have h₁ : vecLpNorm 2 A DΦ ≤ ENNReal.ofReal M * vecLpNorm 2 W gref.grad :=
    hΦ.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hκ)
      (hΦnorm (A \ fillBalls I 3.20) (sdiff_subset.trans hlocal)))
  refine (add_le_add (hi.trans h₁) (hΦnorm U hUW)).trans ?_
  have hOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := ENNReal.one_le_ofReal.mpr hM
  have hadd := add_le_add_right (mul_le_mul_left hOne (vecLpNorm 2 W gref.grad))
    (ENNReal.ofReal M * vecLpNorm 2 W gref.grad)
  rw [one_mul] at hadd
  refine hadd.trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (zero_le_one.trans hM) (zero_le_one.trans hM)]
  congr 2
  ring

end IsotropicDrift.Foundations.DirichletCore
