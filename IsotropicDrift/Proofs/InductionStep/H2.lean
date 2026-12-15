/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# (H2) of the induction step (Section 5, `p.records`(iv))

Admissibility of the new generation and the label count are `p.records`(iv)
(Section 4). The input is the statement `records_and_sealing`
, repeated verbatim.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (H2) at stage `n + 1` (Section 5): the input is the statement `records_and_sealing`
. -/
theorem h2_succ_of_inputs
    (h_records_and_sealing : ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis  p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          -- (i)
          (pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ⊆ c.mask (n + 1) ∧
            ∀ e ∈ (run.state (n + 1) ω).pending,
              ∀ x ∈ region (c.holes (n + 1)) (eBall e.baseCenter e.baseRadius),
                ∀ ε : ℝ, 0 < ε → ∃ y ∈ c.cluster e.owner,
                  PDE.vecEuclideanNorm (x - y) < p.S.r (n + 1) + ε) ∧
          -- (ii)
          (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω → ∀ h : ℕ, h ≤ n → n + 1 ≤ h + 9 →
            ∀ S : Set (PDE.Vec d), c.IsRawSites h S →
              (c.clusterSet h S ∩ cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty →
              ∀ y ∈ c.clusterSet h S, ∀ y' ∈ c.clusterSet h S,
                PDE.vecEuclideanNorm (y - y') ≤ c.aRad h) ∧
          -- (iii)
          (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω →
            SealAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
            ResidualBoundAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
            c.mask n ∩ cube (latticePoint z) (32 * p.S.r (n + 1)) ⊆
              pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ∪ c.newRegion n) ∧
          -- (iv)
          (IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
            LabelCountFive p.S (run.state (n + 1) ω).labels ∧
            ∀ γ ∈ c.admitted n, γ.radius ≤ p.S.r (n + 1) ∧
              ∀ q ∈ groupRecords γ, c.cluster q ⊆ closedEBall γ.center γ.radius))
    : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels := by
  refine h_records_and_sealing.mono ?_
  intro p kit Ω _ P X h run n hrun hI ω hω
  have h4 := (h run n hrun hI ω hω _ rfl).2.2.2
  exact ⟨h4.1, h4.2.1⟩

end IsotropicDrift.Construction

end
