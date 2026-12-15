/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open MeasureTheory

namespace IsotropicDrift

variable {d : ℕ}

/-- (A2) Uniform ellipticity: almost surely, for almost every `x` and every `ξ`,
`ξ·a(x)ξ ≥ λ|ξ|²` and `ξ·a⁻¹(x)ξ ≥ Λ⁻¹|ξ|²`. -/
def Ellipticity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam Lam : ℝ)
    (a : Ω → PDE.Vec d → PDE.Mat d) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ ξ : PDE.Vec d,
    lam * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a ω x) ξ) ∧
      Lam⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a ω x)⁻¹ ξ)

end IsotropicDrift

end
