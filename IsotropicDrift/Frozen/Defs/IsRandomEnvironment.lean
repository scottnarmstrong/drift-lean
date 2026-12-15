/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Matrix.MeasurableSpace

@[expose] public section

open MeasureTheory

namespace IsotropicDrift

variable {d : ℕ}

/-- The environment consists of random measurable fields (Section 1). -/
def IsRandomEnvironment {Ω : Type*} [MeasurableSpace Ω] (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) : Prop :=
  Measurable (Function.uncurry a) ∧ ∀ m, Measurable (Function.uncurry (bs m))

end IsotropicDrift

end
