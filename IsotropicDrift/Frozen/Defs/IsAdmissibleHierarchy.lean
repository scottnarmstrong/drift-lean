/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ENat.Basic
public import IsotropicDrift.Frozen.Defs.CRad
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParameters
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Frozen.Defs.Label
public import IsotropicDrift.Frozen.Defs.IsHierarchy
public import IsotropicDrift.Frozen.Defs.Cube

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- `ℋ` is an admissible hierarchy at stage `n` (Definition `d.hierarchy`, (i)–(iii)), with
`r̂_β = C_rad r̃_β`. -/
def IsAdmissibleHierarchy {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (n : ℕ) (H : Set (Label d)) : Prop :=
  IsHierarchy n H ∧
    (∀ β ∈ H, ∀ β' ∈ H, β ≠ β' → β.generation = β'.generation →
      K.rSep * (β.radius + β'.radius) ≤ PDE.vecEuclideanNorm (β.center - β'.center)) ∧
    (∀ β ∈ H,
      S.r (β.generation - 1) ^ (2.1 * K.tau α) * S.r (β.generation - 9) ≤ β.radius ∧
        cRad d * β.radius ≤ S.r (β.generation - 1) ^ (-(2.25 * K.tau α)) * S.r β.generation) ∧
    ∀ k : ℕ, ∀ y : PDE.Vec d,
      {β ∈ H | β.generation = k ∧ β.center ∈ cube y (S.r k)}.encard ≤
        ((10 ^ d * (20 + S.capN (k + 3)) : ℕ) : ℕ∞)

end IsotropicDrift

end
