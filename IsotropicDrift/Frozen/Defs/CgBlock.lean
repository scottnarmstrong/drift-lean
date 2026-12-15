/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.Data.Matrix.Block
public import PDEFoundation.Ambient.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import IsotropicDrift.Frozen.Defs.Mat2

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The block matrix `𝐀_c = [[s + kᵗ s⁻¹ k, -kᵗ s⁻¹], [-s⁻¹ k, s⁻¹]]` of a matrix `c` with
symmetric part `s` and skew-symmetric part `k` (Section 6). -/
noncomputable def cgBlock (c : PDE.Mat d) : Mat2 d :=
  Matrix.fromBlocks
    (PDE.symmPart c + (PDE.skewPart c).transpose * (PDE.symmPart c)⁻¹ * PDE.skewPart c)
    (-((PDE.skewPart c).transpose * (PDE.symmPart c)⁻¹))
    (-((PDE.symmPart c)⁻¹ * PDE.skewPart c))
    (PDE.symmPart c)⁻¹

end IsotropicDrift

end
