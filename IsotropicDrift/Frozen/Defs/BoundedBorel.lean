/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The bounded Borel sets contained in `U`, which index the local averages of a field in `U`. -/
abbrev BoundedBorel (U : Set (PDE.Vec d)) : Type :=
  {E : Set (PDE.Vec d) // MeasurableSet E ∧ Bornology.IsBounded E ∧ E ⊆ U}

end IsotropicDrift

end
