/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.Mat2
public import IsotropicDrift.Frozen.Defs.IsCGData
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.MatrixExcess

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- `𝓔(U; c, σ) ≤ x`: the coarse-grained matrix of `c` on `U` is defined and its excess relative
to `σ` is at most `x` (Section 6). -/
def ExcessAtMost (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d) (σ x : ℝ) : Prop :=
  IsCGData U c ∧ ∃ A : Mat2 d, IsCoarseGrainedMatrix U c A ∧ matrixExcess A σ ≤ x

end IsotropicDrift

end
