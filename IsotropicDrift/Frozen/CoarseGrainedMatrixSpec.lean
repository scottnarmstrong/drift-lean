/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift.Provider.CoarseGrainedMatrixSpec
public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.Mat2
public import IsotropicDrift.Frozen.Defs.IsCGData
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix

public section

namespace IsotropicDrift

variable {d : ℕ}

/-- Characterization of `𝐀(U; c)`: it satisfies `e.cg.def`, and it is the only matrix that does. -/
theorem coarseGrainedMatrix_spec {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}
    (h : IsCGData U c) :
    IsCoarseGrainedMatrix U c (coarseGrainedMatrix U c h) ∧
      ∀ A : Mat2 d, IsCoarseGrainedMatrix U c A → A = coarseGrainedMatrix U c h :=
  by exact IsotropicDrift.Provider.coarseGrainedMatrix_spec h

end IsotropicDrift

end
