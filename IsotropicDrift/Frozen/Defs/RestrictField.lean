/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import IsotropicDrift.Frozen.Defs.BoundedBorel

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The restriction to `U` of a realization `(a, b₀, b₁, …)`, represented by the integrals of its
components over the bounded Borel subsets of `U`. For `L¹_loc` components these integrals determine
the restriction, and they generate the Borel `σ`-algebra of `L¹_loc(U)`. -/
noncomputable def restrictField (U : Set (PDE.Vec d)) (A : PDE.Vec d → PDE.Mat d)
    (B : ℕ → PDE.Vec d → PDE.Vec d) : BoundedBorel U → PDE.Mat d × (ℕ → PDE.Vec d) :=
  fun E => (Matrix.of fun i j => ∫ x in E.1, A x i j, fun m i => ∫ x in E.1, B m x i)

end IsotropicDrift

end
