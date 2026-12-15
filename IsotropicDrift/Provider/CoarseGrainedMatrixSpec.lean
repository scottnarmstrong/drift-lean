/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix

/-! # Provider for the characterization of the coarse-grained matrix -/

public section

namespace IsotropicDrift.Provider

variable {d : ℕ}

/-- `𝐀(U; c)` satisfies `e.cg.def`, and it is the only matrix that does. -/
theorem coarseGrainedMatrix_spec {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}
    (h : IsCGData U c) :
    IsCoarseGrainedMatrix U c (coarseGrainedMatrix U c h) ∧
      ∀ A : Mat2 d, IsCoarseGrainedMatrix U c A → A = coarseGrainedMatrix U c h :=
  ⟨Classical.choose_spec (existsUnique_isCoarseGrainedMatrix h).exists, fun _ hA =>
    (existsUnique_isCoarseGrainedMatrix h).unique hA
      (Classical.choose_spec (existsUnique_isCoarseGrainedMatrix h).exists)⟩

end IsotropicDrift.Provider

end
