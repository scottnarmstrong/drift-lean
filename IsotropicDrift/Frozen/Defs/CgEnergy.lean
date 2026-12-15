/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import IsotropicDrift.Frozen.Defs.VecPair
public import IsotropicDrift.Frozen.Defs.CgBlock

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The energy `⨍_U ½ X·𝐀_c X` of a field `X = (X₁, X₂)` (Section 6). -/
noncomputable def cgEnergy (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d)
    (X₁ X₂ : PDE.Vec d → PDE.Vec d) : ℝ :=
  ⨍ x in U, (1 / 2 : ℝ) * dotProduct (vec2 (X₁ x) (X₂ x)) (Matrix.mulVec (cgBlock (c x)) (vec2 (X₁ x) (X₂ x)))

end IsotropicDrift

end
