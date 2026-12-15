/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Final.Update
import IsotropicDrift.Proofs.Final.Records
import IsotropicDrift.Proofs.Closing2.ProbabilityGoodEvent
import IsotropicDrift.Proofs.Closing2.Contact
import IsotropicDrift.Proofs.ClosingFinal.Moments
import IsotropicDrift.Proofs.UpdateAMeas.Main

/-!
# The statements `probability_good_event`, `contact`, `moments` (14, Section 4)

The statements on this part of the construction, from `update_a`, `update_d` and the
records.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Proposition `p.probability` (Section 4). -/
theorem probability_good_event (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ z, P {ω | ¬ good p kit run (n + 1) z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2))) :=
  probability_good_event_of_core hd
    (h_update_d := update_d hd)

/-- Lemma `l.contact` (Section 14): the contact group is unique and the expectation of its
core-count weight, restricted to the contact event, satisfies the bound. The contact and core-hit
observables used in `p.moments` are measurable on the realization space (Section 14), so
their compositions with the environment are measurable for the completed measure. -/
theorem contact (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ j : ℕ, 9 ≤ j → IsRunUpTo p kit P X run j →
      (∀ i ≤ j - 1, InductionHypothesis p kit P X run i) →
      ∀ z : Fin d → ℤ,
        (∀ ω : RealSpace d p.Lam, ω.1 ∈ contactEvent p kit run j z →
          ∃! γ, γ ∈ contactGroups p kit run j z ω.1) ∧
        AEMeasurable (fun ω => contactCores p kit run j z (X ω)) P ∧
        NullMeasurableSet (X ⁻¹' contactEvent p kit run j z) P ∧
        NullMeasurableSet (X ⁻¹' coreHitEvent p kit run j z) P ∧
        ∀ q : ℝ, (p.K.upsilon p.α : ℝ) ≤ q → q ≤ 100 * (j + 1 : ℝ) ^ 2 * p.K.upsilon p.α →
          ∫⁻ ω, (X ⁻¹' contactEvent p kit run j z).indicator
            (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
              (q * (contactCores p kit run j z (X ω) : ℝ)))) ω ∂P ≤
            ENNReal.ofReal (2 * p.S.r (j - 9) ^
              (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))) :=
  contact_of_core hd
    (h_update_a := update_a hd)
    (h_records_and_sealing := records_and_sealing hd)
    (h_records_measurable := records_measurable hd)

/-- Proposition `p.moments` (Section 4), `t = n+1`: assumes `𝒮(i)`, `i ≤ n`,
and the clauses (H1)–(H4) at stage `t` (spelled out); concludes (H6) at stage `t`. -/
theorem moments (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      -- (H1)
      (IsLocalState p.Lam (p.S.m (n + 1)) (12 * p.S.r (n + 1)) (run.state (n + 1)) ∧
        IsShiftCovariantState (run.state (n + 1)) ∧
        IsPermCovariantState (run.state (n + 1))) →
      (IsLocalEvents p.Lam (p.S.m (n + 1)) (30 * p.S.r (n + 1)) (good p kit run (n + 1)) ∧
        IsCovariantEvents (good p kit run (n + 1))) →
      -- (H2)
      (∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels) →
      -- (H3)
      |run.sigma (n + 1) - 1| ≤ 2 * p.K.cEff →
      (∀ ω, InRealizationSpace p.Lam ω →
        IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
          (run.state (n + 1) ω).fields.drho ∧
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
          (fun x => (run.state (n + 1) ω).fields.h x i j)
          ((run.state (n + 1) ω).fields.dh i j)) ∧
        (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
        (∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) ∧
        ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels → ∀ ξ : PDE.Vec d,
            PDE.vecEuclideanNorm (PDE.matVecMul ((run.state (n + 1) ω).fields.h x) ξ) ≤
              (p.K.cEff / 2 * (1 - 2 ^ (-(((n + 1 : ℕ) : ℝ) + 1))) -
                  |(run.state (n + 1) ω).fields.rho x - 1|) *
                PDE.vecEuclideanNorm ξ) →
      -- (H4)
      (∀ ω, InRealizationSpace p.Lam ω → ∀ z, good p kit run (n + 1) z ω →
        GoodEventBounds p (holes p (run.state (n + 1) ω).labels) (n + 1) (run.sigma (n + 1))
          (run.state (n + 1) ω) ω z) →
      ∀ z, densityMomentAt P (fun ω => (run.state (n + 1) (X ω)).fields.rho)
          (p.K.upsilon p.α) z ≤ ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α) :=
  moments_of_update_a_seal hd
    (h_update_a := update_a hd)
    (h_records_and_sealing := records_and_sealing hd)

end IsotropicDrift.Construction
