/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.IsBigOGammaOne
public import IsotropicDrift.Frozen.Defs.FieldSigma
public import IsotropicDrift.Frozen.Defs.Increment

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace IsotropicDrift

variable {d : ℕ}

/-- (A3) Scale decomposition: for every `m`, the restrictions of `(a, b₀, …, b_m)` to two sets at
`ℓ^∞` distance greater than `3^m` are independent, and
`‖b_m - b_{m-1}‖_{L̲^{2d}(z + □_m)} ≤ O_{Γ₁}(η λ 3^{-α m})` for every `z ∈ ℤ^d`. -/
def ScaleDecomposition {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam η α : ℝ)
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) : Prop :=
  ∀ m : ℕ,
    (∀ U V : Set (PDE.Vec d), IsOpen U → IsOpen V →
      (∃ r : ℝ, (3 : ℝ) ^ m < r ∧ ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y) →
      Indep (fieldSigma a bs m U) (fieldSigma a bs m V) P) ∧
    ∀ z : Fin d → ℤ,
      IsBigOGammaOne P
        (fun ω => avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ((3 : ℝ) ^ m))
          (fun x => PDE.vecEuclideanNorm (increment bs m ω x)))
        (η * lam * (3 : ℝ) ^ (-(α * m)))

end IsotropicDrift

end
