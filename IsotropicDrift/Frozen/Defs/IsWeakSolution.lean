/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Matrix
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory

namespace IsotropicDrift

variable {d : ℕ}

/-- Weak solution of `-∇·a∇u + b·∇u = f` in `U`, tested against `H¹₀(U)`. -/
def IsWeakSolution (U : Set (PDE.Vec d)) (a : PDE.Vec d → PDE.Mat d)
    (b : PDE.Vec d → PDE.Vec d) (f : PDE.Vec d → ℝ) (u : PDE.H1Function U) : Prop :=
  ∀ φ : PDE.H10Function U,
    IntegrableOn (fun x => PDE.vecDot (PDE.matVecMul (a x) (u.grad x)) (φ.grad x)) U ∧
    IntegrableOn (fun x => PDE.vecDot (b x) (u.grad x) * φ.toFun x) U ∧
    IntegrableOn (fun x => f x * φ.toFun x) U ∧
    (∫ x in U, PDE.vecDot (PDE.matVecMul (a x) (u.grad x)) (φ.grad x)) +
        (∫ x in U, PDE.vecDot (b x) (u.grad x) * φ.toFun x) =
      ∫ x in U, f x * φ.toFun x

end IsotropicDrift

end
