/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.W1p.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift

variable {d : ℕ}

/-- `u ∈ g + H¹₀(U)`. -/
def HasBoundaryValues {U : Set (PDE.Vec d)} {p : ℝ≥0∞} (u : PDE.H1Function U)
    (g : PDE.W1pFunction U p) : Prop :=
  ∃ v : PDE.H10Function U,
    (∀ᵐ x ∂volume.restrict U, u.toFun x - g.toFun x = v.toFun x) ∧
      ∀ᵐ x ∂volume.restrict U, u.grad x - g.grad x = v.grad x

end IsotropicDrift

end
