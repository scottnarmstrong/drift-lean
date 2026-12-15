/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import PDEFoundation.Ambient.Matrix

/-!
# The operator norm of a matrix (Section 3)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The operator norm `|M|` of a matrix for the Euclidean norm (Section 3). -/
noncomputable def matOpNorm (M : PDE.Mat d) : ℝ :=
  sSup ((fun ξ => PDE.vecEuclideanNorm (PDE.matVecMul M ξ)) ''
    {ξ : PDE.Vec d | PDE.vecEuclideanNorm ξ ≤ 1})


end IsotropicDrift.Construction

end
