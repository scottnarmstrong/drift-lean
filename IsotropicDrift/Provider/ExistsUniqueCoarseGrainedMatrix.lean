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
import IsotropicDrift.Foundations.CoarseGrained.ExistsUnique
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic

/-! # Provider for the well-definedness of the coarse-grained matrix -/

public section

namespace IsotropicDrift.Provider

variable {d : ℕ}

/-- Under the hypotheses of Definition `d.cg` there is exactly one matrix satisfying
`e.cg.def` (Section 6 and Lemma `l.cg`(a)). -/
theorem existsUnique_isCoarseGrainedMatrix {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}
    (h : IsCGData U c) : ∃! A : Mat2 d, IsCoarseGrainedMatrix U c A := by
  obtain ⟨hU, hUb, hc, ⟨M, hM⟩, μ, hμ, hell⟩ := h
  exact (existsUnique_congr fun A =>
    Foundations.isCoarseGrainedMatrix_iff_isCoarseGrained A).2
      (Foundations.existsUnique_coarseGrained hU hUb hc hμ hM hell)

end IsotropicDrift.Provider

end
