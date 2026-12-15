/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.LocalComp
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Frozen.Defs.ShiftField
import IsotropicDrift.Proofs.Probability.Contact

/-!
# The statement `contact` from the open core

`contact_of_core`: the statement `contact` (Lemma
`l.contact`, Section 14) from the statements `update_a`, `records_and_sealing`,
`records_measurable`, each written out as in its statement.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The statement `contact` from the statements `update_a`, `records_and_sealing`,
`records_measurable`. -/
theorem contact_of_core (hd : 3 ≤ d)
    -- `update_a`
    (h_update_a :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
      (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
        (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
      (∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
          (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) ∧
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
        let jj' : PDE.Vec d → PDE.Mat d := fun x =>
          (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
        IsW1pLocWithGrad (2 * d : ℕ) (run.upd n ω).rho (run.upd n ω).drho ∧
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.upd n ω).h x i j)
          ((run.upd n ω).dh i j)) ∧
        (∀ x, IsSkew ((run.upd n ω).h x)) ∧
        (∀ x, 0 < χ x) ∧
        (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
          (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels → OpNormLe (jj' x) B) ∧
          A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
        (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
          |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
          OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
            (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
              |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
        (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
          OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)))
    -- `records_and_sealing`
    (h_records_and_sealing :
    ForConstructionsK fun p kit _ _ P X =>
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
    -- `records_measurable`
    (h_records_measurable :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        let m := recordsInputSigma p run (good p kit run) n (thicken (3 * p.S.r (n + 1)) U)
        @Measurable (RealSpace d p.Lam) (State d) m (stateSigma U)
            (fun ω => run.state (n + 1) ω.1) ∧
          ∀ z : Fin d → ℤ, closure (cube (latticePoint z) 1) ⊆ U →
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
            Measurable[m] (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z}) :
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
  contact_of_inputs hd h_records_and_sealing h_records_measurable h_update_a

end IsotropicDrift.Construction

end
