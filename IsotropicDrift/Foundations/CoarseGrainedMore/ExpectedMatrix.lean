/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# The expectation of a random matrix

The entrywise expectation `expectedMatrix A P = (E A_{αβ})`, defined in its own small module with an
exposed body so that it can be unfolded by consumers.
-/

@[expose] public section

open MeasureTheory

namespace IsotropicDrift.Foundations

/-- The expectation of a random matrix with integrable entries. -/
noncomputable def expectedMatrix {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Matrix ι ι ℝ) (P : Measure Ω) : Matrix ι ι ℝ :=
  Matrix.of fun α β => ∫ ω, A ω α β ∂P

end IsotropicDrift.Foundations
