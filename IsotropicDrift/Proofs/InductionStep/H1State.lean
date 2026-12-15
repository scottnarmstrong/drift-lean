/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.InductionStep.Scales
import IsotropicDrift.Proofs.InductionStep.Sigma
import IsotropicDrift.Proofs.Probability.GoodEvent

/-!
# (H1), the state, of the induction step (Section 5)

The updated pair is a local rule at level `m_{n+1}` with reach `9T` (`p.update`(a)); `p.records`(v)
reads it within `3T`, together with the states and good events through stage `n`, whose reach is at
most `30 r_n ≤ T/2`. The state has no event entries, so the composition rule gives reach `12T`.
Covariance is `p.records`(v). The inputs are the statements `update_a`,
`records_equivariant`, `records_perm_equivariant`, `records_measurable`
, repeated verbatim; the statement `records_local` is not needed.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (H1) for the state at stage `n + 1` (Section 5). The inputs are the statements
`update_a` and `records_equivariant`,
`records_perm_equivariant`, `records_measurable`. -/
theorem h1_state_succ_of_inputs
    (h_update_a : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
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
    (h_records_equivariant : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsShiftCovariantState (run.state (n + 1)) ∧
      ∀ (ω : Realization d) (z : Fin d → ℤ),
        InRealizationSpace p.Lam ω → InRealizationSpace p.Lam (ω.shift z) →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let cz := RepairCtx.ofRun p (good p kit run) run (ω.shift z)
        let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
        cz.newLabels n = (output.shift z).labels ∧ cz.pendingNext n = (output.shift z).pending ∧
        ∀ next next' : FieldPair d, c.InstallRel kit n next → cz.InstallRel kit n next' →
          (next'.rho =ᵐ[volume] (next.shift z).rho) ∧
          (next'.h =ᵐ[volume] (next.shift z).h))
    (h_records_perm_equivariant : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsPermCovariantState (run.state (n + 1)) ∧
      ∀ (R : PDE.Mat d), Homogenization.IsSignedPermutationMatrix R →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam (ω.perm R) →
          let c := RepairCtx.ofRun p (good p kit run) run ω
          let cR := RepairCtx.ofRun p (good p kit run) run (ω.perm R)
          let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
          cR.newLabels n = (output.perm R).labels ∧ cR.pendingNext n = (output.perm R).pending ∧
          ∀ next next' : FieldPair d, c.InstallRel kit n next → cR.InstallRel kit n next' →
            (next'.rho =ᵐ[volume] (next.perm R).rho) ∧
            (next'.h =ᵐ[volume] (next.perm R).h))
    (h_records_measurable : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        let m := recordsInputSigma p run (good p kit run) n (thicken (3 * p.S.r (n + 1)) U)
        @Measurable (RealSpace d p.Lam) (State d) m (stateSigma U)
            (fun ω => run.state (n + 1) ω.1) ∧
          ∀ z : Fin d → ℤ, closure (cube (latticePoint z) 1) ⊆ U →
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
            Measurable[m] (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z})

    (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsLocalState p.Lam (p.S.m (n + 1)) (12 * p.S.r (n + 1)) (run.state (n + 1)) ∧
        IsShiftCovariantState (run.state (n + 1)) ∧
        IsPermCovariantState (run.state (n + 1)) := by
  refine (((h_update_a.and h_records_equivariant).and h_records_perm_equivariant).and
    (h_records_measurable.and (forConstructionsK_stepScales hd))).mono ?_
  intro p kit Ω _ P X h run n hrun hI
  obtain ⟨⟨⟨hupd, hshift⟩, hperm⟩, hmeas, hsc⟩ := h
  refine ⟨?_, (hshift run n hrun hI).1, (hperm run n hrun hI).1⟩
  have hup := (hupd run n (hrun.restrict (Nat.le_succ n)) hI
    (fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1)).1
  have hT : 0 ≤ p.S.r (n + 1) := (hsc.r_pos (n + 1)).le
  intro U ho hb
  have hV := isOpen_thicken' (R := 3 * p.S.r (n + 1)) ho
  have hVb := isBounded_thicken' (R := 3 * p.S.r (n + 1)) hb
  have hle := recordsInputSigma_le (p := p) (run := run) (E := good p kit run) (n := n)
    hT (fun k hk => hsc.m_mono k (n + 1) (by omega)) (fun k hk => hsc.reach_le hk)
    (fun k hk => (hI k hk).h1_state.1) (fun k hk => (hI k hk).h1_events.1) hup hV hVb
  have hm := (hmeas run n hrun hI U ho hb).1.mono hle le_rfl
  exact measurable_stateSigma_iff'.mp hm

end IsotropicDrift.Construction

end
