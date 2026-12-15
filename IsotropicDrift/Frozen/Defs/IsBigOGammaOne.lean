/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift

variable {d : ℕ}

/-- `X ≤ O_{Γ₁}(A)`: `P[X > t A] ≤ exp(-t)` for every `t ∈ [1,∞)`, for `A ≥ 0`
(Section 1). -/
def IsBigOGammaOne {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ≥0∞) (A : ℝ) :
    Prop :=
  ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * A) < X ω} ≤ ENNReal.ofReal (Real.exp (-t))

end IsotropicDrift

end
