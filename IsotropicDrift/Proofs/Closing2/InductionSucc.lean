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
import IsotropicDrift.Proofs.Closing2.ExcessNextStage
import IsotropicDrift.Proofs.Closing2.ProbabilityGoodEvent
import IsotropicDrift.Proofs.Closing.ContractionStepSigma
import IsotropicDrift.Proofs.Closing.UnitTraceSolution
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.InductionStep.H1Events
import IsotropicDrift.Proofs.InductionStep.H1State
import IsotropicDrift.Proofs.InductionStep.H2
import IsotropicDrift.Proofs.InductionStep.H3Bound
import IsotropicDrift.Proofs.InductionStep.H3Early
import IsotropicDrift.Proofs.InductionStep.H3Positive
import IsotropicDrift.Proofs.InductionStep.H4
import IsotropicDrift.Proofs.RecordsEquivInstall.Records
import IsotropicDrift.Proofs.SweepInstall.Input

/-!
# The statement `induction_succ` from the open core

`induction_succ_of_core`: the statement `induction_succ` (the
induction step, Section 5) from the statements `update_a`, `update_d`,
`records_and_sealing`, `records_measurable`, `installed_fields`, `moments`, each written out as in
its statement.

This is the successor step of `induction_succ_of_inputs` (`Proofs/InductionStep/Succ`) with the
inputs that the assembly does not use (`update_b`, `update_c`, `records_local`,
`contraction_step_excess`) removed, and the proved inputs discharged.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The statement `induction_succ` from the statements `update_a`, `update_d`, `records_and_sealing`,
`records_measurable`, `installed_fields`, `moments`. -/
theorem induction_succ_of_core (hd : 3 ≤ d)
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
    -- `update_d`
    (h_update_d :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) ∧
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (stageTest p kit run n)) ∧
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α)))))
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
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z})
    -- `installed_fields`
    (h_installed_fields :
    ForConstructionsKC fun C p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          -- (i)
          (IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
              (run.state (n + 1) ω).fields.drho ∧
            ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.state (n + 1) ω).fields.h x i j)
              ((run.state (n + 1) ω).fields.dh i j)) ∧
          (∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume.restrict (repairBall γ)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x =
              (c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x) • c.eNew n x +
                c.rGroup kit n γ (w γ) x) ∧
          (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = c.eNew n x) ∧
          (∀ᵐ x ∂(volume.restrict (c.newRegion n)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0) ∧
          -- (ii)
          (∀ γ ∈ c.admitted n, ∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
            |c.gGroup n γ (w γ) x - 1| + matOpNorm (c.haddGroup kit n γ (w γ) x) ≤
              (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) * c.profile n γ x) ∧
          (∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
            |c.gAll n w x - 1| + matOpNorm (c.hAddAll kit n w x) ≤
              C * p.S.r n ^ (-(0.17 * p.K.tau p.α))) ∧
          -- (iii)
          (ENNReal.ofReal (p.S.r (n + 1)) *
              eLpNorm (fun x => PDE.vecEuclideanNorm (c.rAll kit n w x)) ⊤ volume ≤
            ENNReal.ofReal (C * p.S.r n ^ (-(2.19 * p.K.tau p.α)))) ∧
          -- (iv)
          ∀ x : PDE.Vec d,
            volume (cube x (p.S.r (n + 1))) / 2 ≤
              volume (cube x (p.S.r (n + 1)) \
                ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
                  eBall β.center (4 * (cRad d * β.radius))) ∧
            avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)))
                (cube x (p.S.r (n + 1)) \
                  ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
                    eBall β.center (4 * (cRad d * β.radius)))
                ((removedSet p (n + 1) (run.state (n + 1) ω).labels)ᶜ.indicator fun y =>
                  |c.gAll n w y - 1| + matOpNorm (c.hAddAll kit n w y)) ≤
              ENNReal.ofReal (C * p.S.r n ^ (-(2.55 * p.K.tau p.α))))
    -- `moments`
    (h_moments :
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
          (p.K.upsilon p.α) z ≤ ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α)) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      InductionHypothesis p kit P X run (n + 1) := by
  have h_records_equivariant := records_equivariant_of_update_a hd h_update_a
  have h_records_perm_equivariant := records_perm_equivariant_of_update_a hd h_update_a
  have h1s := h1_state_succ_of_inputs h_update_a h_records_equivariant h_records_perm_equivariant
    h_records_measurable hd
  have h1e := h1_events_succ_of_inputs h_update_d hd
  have h2 := h2_succ_of_inputs h_records_and_sealing
  have h3s := h3_sigma_succ_of_inputs (contraction_step_sigma hd)
  have h3p := h3_pos_skew_succ_of_inputs h_update_a h_records_and_sealing
    (unit_trace_solution_of_open hd h_update_a) (installation_sweep_input hd) hd
  have h3b := h3_bound_succ_of_inputs h_update_a h_records_and_sealing h_installed_fields hd
  have h4 := h4_succ_of_inputs h_records_and_sealing
    (excess_next_stage_of_core hd h_update_a h_records_and_sealing h_installed_fields)
  have h5 := probability_good_event_of_core hd h_update_d
  refine ((((h1s.and h1e).and (h2.and h3s)).and ((h3p.and h3b).and h4)).and
    (h5.and h_moments)).mono ?_
  intro p kit Ω _ P X h run n hrun hI
  obtain ⟨⟨⟨⟨h1s, h1e⟩, h2, h3s⟩, ⟨h3p, h3b⟩, h4⟩, h5, h6⟩ := h
  have H1s := h1s run n hrun hI
  have H1e := h1e run n hrun hI
  have H2 := h2 run n hrun hI
  have H3s := h3s run n hrun hI
  have H3 : ∀ ω, InRealizationSpace p.Lam ω →
      IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
        (run.state (n + 1) ω).fields.drho ∧
      (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.state (n + 1) ω).fields.h x i j)
        ((run.state (n + 1) ω).fields.dh i j)) ∧
      (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
      (∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
        -(run.state (n + 1) ω).fields.h x) ∧
      ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
        x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels → ∀ ξ : PDE.Vec d,
          PDE.vecEuclideanNorm (PDE.matVecMul ((run.state (n + 1) ω).fields.h x) ξ) ≤
            (p.K.cEff / 2 * (1 - 2 ^ (-(((n + 1 : ℕ) : ℝ) + 1))) -
                |(run.state (n + 1) ω).fields.rho x - 1|) *
              PDE.vecEuclideanNorm ξ := by
    intro ω hω
    exact ⟨(h3_regular_succ hrun ω).1, (h3_regular_succ hrun ω).2, (h3p run n hrun hI ω hω).1,
      (h3p run n hrun hI ω hω).2, h3b run n hrun hI ω hω⟩
  have H4 := h4 run n hrun hI
  exact
    { h1_state := H1s
      h1_events := H1e
      h2 := H2
      h3_sigma := H3s
      h3 := H3
      h4 := H4
      h5 := h5 run n hrun hI
      h6 := h6 run n hrun hI H1s H1e H2 H3s H3 H4 }

end IsotropicDrift.Construction

end
