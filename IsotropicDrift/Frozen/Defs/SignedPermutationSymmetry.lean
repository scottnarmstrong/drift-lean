/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.Matrix
public import Homogenization.Geometry.SignedPermutation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import IsotropicDrift.Frozen.Defs.RestrictField

@[expose] public section

open MeasureTheory

namespace IsotropicDrift

variable {d : ℕ}

/-- (A4) Symmetry: for every signed permutation matrix `R`, the sequence
`(Rᵗ a(R·) R, Rᵗ b₀(R·), Rᵗ b₁(R·), …)` has the same law as `(a, b₀, b₁, …)`. -/
def SignedPermutationSymmetry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) : Prop :=
  ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
    P.map (fun ω => restrictField Set.univ
        (fun x => R.transpose * a ω (PDE.matVecMul R x) * R)
        (fun m x => PDE.matVecMul R.transpose (bs m ω (PDE.matVecMul R x)))) =
      P.map (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω))

end IsotropicDrift

end
