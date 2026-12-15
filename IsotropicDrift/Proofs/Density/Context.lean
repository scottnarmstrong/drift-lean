/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContractionStep2.Combine
public import IsotropicDrift.Proofs.Density.DensityScales
public import IsotropicDrift.Construction.GeometryInterface
import IsotropicDrift.Proofs.Density.CellMoments
import IsotropicDrift.Proofs.Density.Exterior
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The standing context of the mean-density statement

Under the construction prefix: the measure is a probability measure, the environment is the
realization of a random environment, which lies in the realization space almost surely, the
scale facts of Section 15 hold, and the exterior of an admissible hierarchy has
positive volume.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The standing context holds under the construction prefix. -/
theorem forConstructionsK_context (hd : 3 ≤ d) :
    ForConstructionsK fun p _ _ _ P X =>
      IsProbabilityMeasure P ∧
      (∃ (a : _ → PDE.Vec d → PDE.Mat d) (bs : ℕ → _ → PDE.Vec d → PDE.Vec d),
        IsRandomEnvironment a bs ∧ X = realize a bs ∧
          ∀ᵐ ω ∂P, InRealizationSpace p.Lam (X ω)) ∧
      DensityScales p := by
  intro κ
  unfold EventuallyDim
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall
    fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall
    fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  intro K _ _ _ _ _ E _ _ _ α hα hαd
  unfold EventuallyScales
  filter_upwards [eventually_densityScales K E hd hα] with m hm
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with η hη
  intro S hS Lam hL1 hL2 Ω _ P hP a bs henv hst hell hsd hsym _ _
  exact ⟨hP, ⟨a, bs, henv, rfl, ae_realize_mem_realizationSpace hd hα hη henv hell hsd⟩, hm S hS η Lam⟩

/-- A scale statement gives a statement under the construction prefix. -/
theorem forConstructionsK_of_hierarchyScales
    {Q : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ForHierarchyScales d Q) (R : ConstructionParams d → Prop)
    (hR : ∀ p : ConstructionParams d, Q p.K p.α p.S → R p) :
    ForConstructionsK fun p _ _ _ _ _ => R p := by
  intro κ
  unfold ForHierarchyScales EventuallyDim EventuallyScales at h
  unfold EventuallyDim EventuallyScales
  filter_upwards [h] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h] with cCap h
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize h K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  filter_upwards [h] with m h
  filter_upwards [h] with η h
  intro S hS Lam _ _ Ω _ P _ a bs _ _ _ _ _ _ _
  exact hR ⟨K, E, α, S, η, Lam⟩ (h S hS)

/-- The exterior of an admissible hierarchy has positive volume. -/
theorem forConstructionsK_exterior (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p _ _ _ _ _ =>
      ∀ n H, IsAdmissibleHierarchy p.S n H → 0 < volume (Vext p H) :=
  forConstructionsK_of_hierarchyScales (d := d) (exterior_volume_pos hd)
    (fun p => ∀ n H, IsAdmissibleHierarchy p.S n H → 0 < volume (Vext p H)) fun _ h => h

end IsotropicDrift.Construction

end
