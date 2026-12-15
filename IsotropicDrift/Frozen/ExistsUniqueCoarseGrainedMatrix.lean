/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift.Provider.ExistsUniqueCoarseGrainedMatrix
public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.Mat2
public import IsotropicDrift.Frozen.Defs.IsCGData
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix

public section

namespace IsotropicDrift

variable {d : ℕ}

/-- Well-definedness of the coarse-grained matrix: under the hypotheses of Definition `d.cg` there
is exactly one matrix satisfying `e.cg.def` (Section 6 and Lemma `l.cg`(a)). -/
theorem existsUnique_isCoarseGrainedMatrix {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}
    (h : IsCGData U c) : ∃! A : Mat2 d, IsCoarseGrainedMatrix U c A :=
  by exact IsotropicDrift.Provider.existsUnique_isCoarseGrainedMatrix h

end IsotropicDrift

end
