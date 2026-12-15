/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Faces.Energy
import IsotropicDrift.Proofs.ContractionStep2.RatioBound

/-!
# `stage_reference_ratio_bound`, closed

Closed form of `stage_reference_ratio_bound`: the hypothesis `hFacesE` is `faces_energy`.
-/

public section

open PDE Filter Set MeasureTheory Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem stage_reference_ratio_bound_closed (hd : 3 ≤ d) :
    ∃ B : ℝ, 1 ≤ B ∧ ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      0 < run.sigma n ∧ 0 < run.sigma (n + 1) ∧
        run.sigma (n + 1) / run.sigma n ≤ B ∧ run.sigma n / run.sigma (n + 1) ≤ B :=
  stage_reference_ratio_bound hd (faces_energy hd)

end IsotropicDrift.Construction

end
