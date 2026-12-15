/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift.Provider.ExistsDriftLimit
public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.IsDriftLimit

public section

open MeasureTheory

universe u

namespace IsotropicDrift

/-- The series `b = ∑ (b_m - b_{m-1})` converges almost surely in `L^{2d}_loc`, and its limit is unique
almost everywhere (Section 1). -/
theorem exists_driftLimit (d : ℕ) (hd : 3 ≤ d) (α : ℝ) (hα : 1 < α) (hαd : α ≤ d / 2)
    (lam η : ℝ) (hlam : 0 < lam) (hη : 0 < η)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs) :
    (∃ b : Ω → PDE.Vec d → PDE.Vec d, IsDriftLimit P bs b) ∧
      ∀ b b' : Ω → PDE.Vec d → PDE.Vec d, IsDriftLimit P bs b → IsDriftLimit P bs b' →
        ∀ᵐ ω ∂P, b ω =ᵐ[volume] b' ω :=
  by exact IsotropicDrift.Provider.exists_driftLimit d hd α hα hαd lam η hlam hη Ω P a bs henv hscale

end IsotropicDrift

end
