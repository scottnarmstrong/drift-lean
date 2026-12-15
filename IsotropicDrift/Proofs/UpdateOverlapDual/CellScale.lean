/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts

/-!
# The cells are small against the substep scales

At a large base scale `2 √d r_{n-1} ≤ s_ν` for every stage and substep (the hypothesis of the
mass bound `e.upd.mass`, Section 11), in the form `ForHierarchyScales`.
-/

public section

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

theorem overlapDual_cell_scale :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
      2 * Real.sqrt d * (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d).rShifted (n + 1) ≤
        substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n ν := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  obtain ⟨mbar, hmbar⟩ := UpdateConcentration.eventually_cell_scale K hα
  exact ⟨mbar, fun T hT E η Λ n ν => hmbar ⟨K, E, α, T, η, Λ⟩ rfl rfl hT n ν⟩

end IsotropicDrift.UpdateOverlapDual

end
