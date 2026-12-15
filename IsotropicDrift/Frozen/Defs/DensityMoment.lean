/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import IsotropicDrift.Frozen.Defs.TriadicCube

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift

variable {d : ℕ}

/-- `𝔼[sup_{□₀} ρ^Υ + sup_{□₀} ρ^{-Υ}]`, suprema over the continuous representative. -/
noncomputable def densityMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Ω → PDE.Vec d → ℝ) (Υ : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (⨆ x ∈ triadicCube d 0, ENNReal.ofReal (ρ ω x ^ Υ)) +
    ⨆ x ∈ triadicCube d 0, ENNReal.ofReal ((ρ ω x)⁻¹ ^ Υ) ∂P

end IsotropicDrift

end
