/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.Mat2
public import IsotropicDrift.Frozen.Defs.IsCGData
public import IsotropicDrift.Frozen.ExistsUniqueCoarseGrainedMatrix

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The coarse-grained matrix `𝐀(U; c)`, the unique matrix satisfying `e.cg.def`. -/
noncomputable def coarseGrainedMatrix (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d)
    (h : IsCGData U c) : Mat2 d :=
  Classical.choose (existsUnique_isCoarseGrainedMatrix h).exists

end IsotropicDrift

end
