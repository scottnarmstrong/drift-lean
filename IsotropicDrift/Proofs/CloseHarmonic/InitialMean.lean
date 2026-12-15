/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Faces.Energy
import IsotropicDrift.Proofs.ContractionStep2.InitialMean

/-!
# `stage_initial_mean_le`, closed

Closed form of `stage_initial_mean_le`: the hypothesis `hFacesE` is `faces_energy`.
-/

public section

open PDE Filter Set MeasureTheory Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem stage_initial_mean_le_closed (hd : 3 ≤ d) :
    ∃ B : ℝ, 0 ≤ B ∧ ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ z : Fin d → ℤ, ∀ Y : Mat2 d, IsMeanCoarseGrained P (cube (latticePoint z) (p.S.r n))
        (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω)) (X ω)
          (run.sigma n) (cube (latticePoint z) (p.S.r n))) Y →
        LoewnerLE Y ((1 + p.S.eps n + B * Real.exp (-(p.S.m n : ℝ) ^ 2)) • bSigma (run.sigma n)) :=
  stage_initial_mean_le hd (faces_energy hd)

end IsotropicDrift.Construction

end
