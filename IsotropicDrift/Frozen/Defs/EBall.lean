/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The Euclidean ball `B_r(x)` (the norm `|·|` of the paper is Euclidean). -/
def eBall (x : PDE.Vec d) (r : ℝ) : Set (PDE.Vec d) :=
  {y | PDE.vecEuclideanNorm (y - x) < r}

end IsotropicDrift

end
