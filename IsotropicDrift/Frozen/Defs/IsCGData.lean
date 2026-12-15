/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

@[expose] public section

open MeasureTheory

namespace IsotropicDrift

variable {d : ℕ}

/-- The standing hypotheses of Definition `d.cg` on `(U, c)`: `U` bounded and open, `c` measurable
and bounded on `U`, with symmetric part `s_c ≥ μ Id` for some `μ > 0` (Section 6).
The paper asks for a bounded Lipschitz domain; the coarse-grained matrix is well defined on every
bounded open set (`existsUnique_isCoarseGrainedMatrix`). -/
def IsCGData (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ AEStronglyMeasurable c (volume.restrict U) ∧
    (∃ M : ℝ, ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
      PDE.vecEuclideanNorm (PDE.matVecMul (c x) ξ) ≤ M * PDE.vecEuclideanNorm ξ) ∧
    ∃ μ : ℝ, 0 < μ ∧ ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
      μ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (c x)) ξ)

end IsotropicDrift

end
