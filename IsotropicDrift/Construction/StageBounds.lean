/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.Configurations
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Construction.Reference
public import IsotropicDrift.Frozen.Defs.IsCGData
public import IsotropicDrift.Frozen.Defs.ExcessAtMost
public import IsotropicDrift.Frozen.Defs.MatrixExcess
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParametersM
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Frozen.Defs.ScaleParametersMShifted
public import IsotropicDrift.Frozen.Defs.NSub
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import Mathlib.Data.Set.Card
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.StructureBounds
public import IsotropicDrift.Frozen.Defs.NegNorm
public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage

/-!
# Stage data and bounds predicates of `t.structure` (Section 3)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The stage data of `t.structure` at stage `N` (Section 3): the range of `σ`,
positivity, regularity, skew symmetry and admissibility. -/
def IsStageData {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (N : ℕ) (σ : ℝ)
    (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d) (h : PDE.Vec d → PDE.Mat d)
    (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d) (H : Set (Label d)) : Prop :=
  1 / 2 ≤ σ ∧ σ ≤ 2 ∧ Continuous ρ ∧ (∀ x, 0 < ρ x) ∧
    IsW1pLocWithGrad (2 * d : ℕ) ρ Dρ ∧ (∀ x, (h x).transpose = -h x) ∧
    (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => h x i j) (Dh i j)) ∧
    IsAdmissibleHierarchy S N H

/-- The bounds of `t.structure`(ii) at scale `3^m` (Section 3): at most `C m²`
exceptional balls of radius `4√d 3^{(1-τ/8)m}` (Section 15), and the four estimates for the
data of stage `n(m)`. -/
def StructureBoundsAt {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (C : ℝ)
    (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d) (σ : ℝ)
    (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d) (h : PDE.Vec d → PDE.Mat d)
    (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d) (H : Set (Label d)) (m : ℕ) : Prop :=
  ∃ centers : Finset (PDE.Vec d), (centers.card : ℝ) ≤ C * (m : ℝ) ^ 2 ∧
    StructureBounds S C a b (S.stage m) σ ρ Dρ h Dh H m
      (⋃ x ∈ centers, eBall x (4 * Real.sqrt d * (3 : ℝ) ^ ((1 - K.tau α / 8) * m)))

/-- The bounds of `t.structure`(iii) at scale `3^m` (Section 3): (ii) with
`B_* = ∅`, the weak estimate and the `L²` bound for the density. -/
def StructureSourceBoundsAt {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (C : ℝ) (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d) (σ : ℝ)
    (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d) (h : PDE.Vec d → PDE.Mat d)
    (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d) (H : Set (Label d)) (ρbar : ℝ) (m : ℕ) :
    Prop :=
  StructureBounds S C a b (S.stage m) σ ρ Dρ h Dh H m ∅ ∧
    ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * negNorm (triadicCube d m) (fun x => ρ x - ρbar) ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4))) ∧
    avgLpNorm 2 (triadicCube d m) ρ ≤ 3


end IsotropicDrift.Construction

end
