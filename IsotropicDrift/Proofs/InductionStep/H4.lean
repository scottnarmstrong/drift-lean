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
# (H4) of the induction step (Section 5, `p.records`(iii), `p.energy`)

On `𝒢_{n+1}(z)`, the clauses (s) and (b) are `p.records`(iii) and the clause (a) is `p.energy`.
The inputs are the statements `records_and_sealing` and
`excess_next_stage`, repeated verbatim.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (H4) at stage `n + 1` (Section 5). The inputs are the statements
`records_and_sealing` and `excess_next_stage`
. -/
theorem h4_succ_of_inputs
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
    (h_excess_next_stage : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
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
          (run.sigma (n + 1)) (p.epsLadder (n + 1) k))
    : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω, InRealizationSpace p.Lam ω → ∀ z, good p kit run (n + 1) z ω →
        GoodEventBounds p (holes p (run.state (n + 1) ω).labels) (n + 1) (run.sigma (n + 1))
          (run.state (n + 1) ω) ω z := by
  refine (h_records_and_sealing.and h_excess_next_stage).mono ?_
  intro p kit Ω _ P X h run n hrun hI ω hω z hz
  obtain ⟨hrec, hexc⟩ := h
  obtain ⟨hs, hb, -⟩ := (hrec run n hrun hI ω hω _ rfl).2.2.1 z hz
  obtain ⟨h0, h12⟩ := hexc run n hrun hI ω hω z hz
  refine ⟨hs, ?_, hb⟩
  intro k hk y hy hdisj
  rcases Nat.lt_or_ge k 1 with hk0 | hk1
  · obtain rfl : k = 0 := by omega
    have e1 : p.rShifted (n + 1 + 2 - 0) = p.S.r (n + 1) := rfl
    have e2 : p.epsLadder (n + 1) 0 = p.S.eps (n + 1) := by
      simp [ConstructionParams.epsLadder, ConstructionParams.epsFactor,
        ConstructionParams.epsShifted, ScaleParameters.eps, ScaleParameters.r,
        ScaleParameters.m, ConstructionParams.rShifted]
    rw [e1] at hy ⊢
    rw [e2]
    exact h0 y hy
  · have hy' : cube (latticePoint y) (p.rShifted (n + 3 - k)) ⊆
        cube (latticePoint z) (4 * p.S.r (n + 1)) := by
      have : n + 1 + 2 - k = n + 3 - k := by omega
      rwa [this] at hy
    have hd' := hdisj.resolve_left (by omega)
    have hd'' : Disjoint (cube (latticePoint y) (p.rShifted (n + 3 - k)))
        (continuingMaterial (holes p (run.state (n + 1) ω).labels) (run.state (n + 1) ω).pending
          (((n + 1 : ℕ) : ℤ) - k)) := by
      have : n + 1 + 2 - k = n + 3 - k := by omega
      rwa [this] at hd'
    have := h12 k hk1 hk y hy' hd''
    have e : n + 1 + 2 - k = n + 3 - k := by omega
    rw [e]
    exact this

end IsotropicDrift.Construction

end
