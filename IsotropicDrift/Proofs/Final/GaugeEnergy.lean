/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Final.Records
import IsotropicDrift.Proofs.Final.Install
import IsotropicDrift.Proofs.Closing2.ExcessNextStage
import IsotropicDrift.Proofs.UpdateAMeas.Main

/-!
# The statement `excess_next_stage` (`p.energy`, Section 4)

The statements on this part of the construction, from `update_a` and the library statements.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Proposition `p.energy` (Section 4). Part (ii) has `j = n+1-k`, `k ∈ {1,2}`,
that is `j ∈ {n, n-1}`, with `r_j = rShifted (n+3-k)` (so `r_{-1}` at `n = 0`) and
`ε_{n+1,j} = epsLadder (n+1) k`. The proviso is disjointness from the continuing regions of
`𝒫_{n+1}` of date `≥ j`. -/
theorem excess_next_stage (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω, InRealizationSpace p.Lam ω → ∀ z, good p kit run (n + 1) z ω →
      let D := holes p (run.state (n + 1) ω).labels
      (∀ y : Fin d → ℤ,
        cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)) →
        ExcessAtMost (cube (latticePoint y) (p.S.r (n + 1)))
          (cubeCoeff p.K D (run.state (n + 1) ω) ω (run.sigma (n + 1))
            (cube (latticePoint y) (p.S.r (n + 1))))
          (run.sigma (n + 1)) (p.S.eps (n + 1))) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ y : Fin d → ℤ,
        cube (latticePoint y) (p.rShifted (n + 3 - k)) ⊆
          cube (latticePoint z) (4 * p.S.r (n + 1)) →
        Disjoint (cube (latticePoint y) (p.rShifted (n + 3 - k)))
          (continuingMaterial D (run.state (n + 1) ω).pending (((n + 1 : ℕ) : ℤ) - k)) →
        ExcessAtMost (cube (latticePoint y) (p.rShifted (n + 3 - k)))
          (cubeCoeff p.K D (run.state (n + 1) ω) ω (run.sigma (n + 1))
            (cube (latticePoint y) (p.rShifted (n + 3 - k))))
          (run.sigma (n + 1)) (p.epsLadder (n + 1) k) :=
  excess_next_stage_of_core hd
    (h_update_a := update_a hd)
    (h_records_and_sealing := records_and_sealing hd)
    (h_installed_fields := installed_fields hd)

end IsotropicDrift.Construction
