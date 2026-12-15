/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Data.Set.Card
public import IsotropicDrift.Frozen.Defs.Label

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- `ℋ` is a hierarchy at stage `n`: a locally finite family of labels in
`ℝ^d × (0,∞) × {9,…,n}` (Definition `d.hierarchy`). It is empty if `n ≤ 8`. -/
def IsHierarchy (n : ℕ) (H : Set (Label d)) : Prop :=
  (∀ β ∈ H, 0 < β.radius ∧ 9 ≤ β.generation ∧ β.generation ≤ n) ∧
    ∀ S : Set (PDE.Vec d), Bornology.IsBounded S → {β ∈ H | β.center ∈ S}.Finite

end IsotropicDrift

end
