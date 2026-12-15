/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.Data.Set.Card
public import IsotropicDrift.Frozen.Defs.Label
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.ScaleParameters
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN

/-!
# The propagated label count (`e.ind.count`)
-/

@[expose] public section



namespace IsotropicDrift.Construction

variable {d : ℕ}


/-- The propagated label count `e.ind.count`: at most `5(20 + N_{j+3})` centers of generation `j`
per cube of side `r_j`. -/
def LabelCountFive {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (H : Set (Label d)) : Prop :=
  ∀ k : ℕ, ∀ y : PDE.Vec d,
    {β ∈ H | β.generation = k ∧ β.center ∈ cube y (S.r k)}.encard ≤
      ((5 * (20 + S.capN (k + 3)) : ℕ) : ℕ∞)

end IsotropicDrift.Construction

end
