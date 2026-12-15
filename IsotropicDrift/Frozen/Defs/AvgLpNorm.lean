/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift

variable {d : ℕ}

/-- The volume-normalized norm `‖v‖_{L̲^p(U)} = (⨍_U |v|^p)^{1/p}` (Section 1), for
sets `U` of positive finite volume. -/
noncomputable def avgLpNorm (p : ℝ≥0∞) (U : Set (PDE.Vec d)) (v : PDE.Vec d → ℝ) : ℝ≥0∞ :=
  eLpNorm v p ((volume U)⁻¹ • volume.restrict U)

end IsotropicDrift

end
