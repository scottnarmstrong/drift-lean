/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Sobolev.H1.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory

namespace IsotropicDrift

variable {d : ℕ}

/-- `g ∈ L²_{sol,0}(U)`: `g ∈ L²(U;ℝ^d)` and `∫_U g·∇φ = 0` for every `φ ∈ H¹(U)`
(Section 6). -/
def IsSolZero (U : Set (PDE.Vec d)) (g : PDE.Vec d → PDE.Vec d) : Prop :=
  (∀ i : Fin d, MemLp (fun x => g x i) 2 (volume.restrict U)) ∧
    ∀ φ : PDE.H1Function U, ∫ x in U, PDE.vecDot (g x) (φ.grad x) = 0

end IsotropicDrift

end
