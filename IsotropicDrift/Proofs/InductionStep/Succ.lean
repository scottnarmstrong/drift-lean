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
import IsotropicDrift.Proofs.InductionStep.H1Events
import IsotropicDrift.Proofs.InductionStep.H1State
import IsotropicDrift.Proofs.InductionStep.H2
import IsotropicDrift.Proofs.InductionStep.H3Bound
import IsotropicDrift.Proofs.InductionStep.H3Early
import IsotropicDrift.Proofs.InductionStep.H3Positive
import IsotropicDrift.Proofs.InductionStep.H4

/-!
# The induction step of Theorem `t.induction` (Section 5)

`𝒮(0), …, 𝒮(n)` give `𝒮(n+1)` for a run through stage `n + 1`, clause by clause: (H1)
`h1_state_succ_of_inputs` and `h1_events_succ_of_inputs`, (H2) `h2_succ_of_inputs`, (H3)
`h3_sigma_succ_of_inputs`, `h3_regular_succ`, `h3_pos_skew_succ_of_inputs` and
`h3_bound_succ_of_inputs`, (H4) `h4_succ_of_inputs`, (H5) the statement `probability_good_event`, and
(H6) the statement `moments`, whose hypotheses are (H1)–(H4) at stage `n + 1`.

The inputs are, verbatim, the statements `update_a`, `update_b`, `update_c`, `update_d`,
`records_and_sealing`, `records_equivariant`,
`records_perm_equivariant`, `records_local`, `records_measurable`,
`installed_fields`, `installation_sweep_input`,
`contraction_step_sigma`, `contraction_step_excess`,
`excess_next_stage`,
`probability_good_event`, `moments` and
`unit_trace_solution`.
The inputs `update_b`, `update_c`, `records_local` and `contraction_step_excess` are not used by
the assembly.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The induction step (Section 5): the statement `induction_succ`
 from the statements of the propositions it assembles. -/
theorem induction_succ_of_inputs (hd : 3 ≤ d)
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
    (_h_update_b :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ D : Hole d,
          IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D →
          ∀ᵐ x ∂volume.restrict D.carrier,
            gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
              (run.upd n ω).dh x = 0)
    (_h_update_c :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        IsStepReferenceScalar p P X run n →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
          good p kit run (n + 1) z ω →
          (∀ D : Hole d, IsSelectedHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D →
            (D.carrier ∩ cube (latticePoint z) (34 * p.S.r (n + 1))).Nonempty →
            IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D) ∧
          ∀ x : PDE.Vec d, cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1)) →
            ENNReal.ofReal (p.S.r (n + 1)) *
                avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1)))
                  (((RepairCtx.ofRun p (good p kit run) run ω).mask n)ᶜ.indicator fun y => PDE.vecEuclideanNorm
                    (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
                      (run.upd n ω).dh y)) ≤
              ENNReal.ofReal (1 / 2 * p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ))))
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
    (h_records_equivariant :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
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
    (h_records_perm_equivariant :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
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
    (_h_records_local :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω ω' : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
          let c := RepairCtx.ofRun p (good p kit run) run ω
          let c' := RepairCtx.ofRun p (good p kit run) run ω'
          ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
            c.AgreeOn c' (thicken (3 * p.S.r (n + 1)) U) n →
            labelsMeeting U (c.newLabels n) = labelsMeeting U (c'.newLabels n) ∧
            pendingMeeting U (c.pendingNext n) = pendingMeeting U (c'.pendingNext n) ∧
            {q ∈ c.recordsOfDate n | (c.cluster q ∩ U).Nonempty} =
              {q ∈ c'.recordsOfDate n | (c'.cluster q ∩ U).Nonempty} ∧
            ∀ next next' : FieldPair d, c.InstallRel kit n next → c'.InstallRel kit n next' →
              ∀ᵐ x ∂volume.restrict U, next.rho x = next'.rho x ∧ next.h x = next'.h x)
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
    (h_contraction_step_sigma :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n →
        InductionHypothesis p kit P X run n →
        IsStepReferenceScalar p P X run n →
        |Real.log (run.sigma (n + 1) / run.sigma n)| ≤ 4 * p.S.eps n ∧
          ((∀ i ≤ n, InductionHypothesis p kit P X run i) →
            |run.sigma (n + 1) - 1| ≤ 2 * p.K.cEff))
    (_h_contraction_step_excess :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run (n + 1) →
        InductionHypothesis p kit P X run n →
        ∀ ω, InRealizationSpace p.Lam ω → ∀ z, good p kit run (n + 1) z ω →
        ∀ y : Fin d → ℤ,
          cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)) →
          ExcessAtMost (cube (latticePoint y) (p.S.r (n + 1)))
            (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
              (cube (latticePoint y) (p.S.r (n + 1))))
            (run.sigma (n + 1)) (p.S.eps (n + 1) / 8))
    (h_excess_next_stage :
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
            (run.sigma (n + 1)) (p.epsLadder (n + 1) k))
    (h_probability_good_event :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ z, P {ω | ¬ good p kit run (n + 1) z (X ω)} ≤
          ENNReal.ofReal (Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2))))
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
            (p.K.upsilon p.α) z ≤ ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α))
    (h_unit_trace_solution :
      ∃ cS : ℝ, 2 ≤ cS ∧ ∃ C : ℝ,
      ForConstructionsK fun p kit _ _ P X =>
        cS ≤ p.K.cShell → ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
          (∀ i ≤ n, InductionHypothesis p kit P X run i) →
          (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∀ γ ∈ c.admitted n,
            (∃ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
                c.IsUnitSolution n γ u du ∧ ContinuousOn u (repairBall γ) ∧
                IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du) ∧
            (∀ (u u' : PDE.Vec d → ℝ) (du du' : PDE.Vec d → PDE.Vec d),
                c.IsUnitSolution n γ u du → c.IsUnitSolution n γ u' du' →
                (∀ᵐ x ∂(volume.restrict (repairBall γ)), u x = u' x) ∧
                  ∀ᵐ x ∂(volume.restrict (repairBall γ)), du x = du' x) ∧
            ∀ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
              c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
              IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du ∧
              (∀ x ∈ repairBall γ, 0 < u x) ∧
              (∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius),
                ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
                  u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) ∧
              (∀ x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius),
                |u x - 1| ≤ C * c.profile n γ x ∧
                  c.profile n γ x ≤ C * p.S.r n ^ (-(0.19 * p.K.tau p.α))))
    (h_installation_sweep_input :
      ForConstructionsK fun p kit _ _ P X =>
        ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let Us := dilatedBalls p n (c.nextLabels n) ⟨6, by decide⟩
        let Vs := dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩
        (∀ γ ∈ c.admitted n,
          (∃ Dζ, VecMemLp ⊤ Set.univ Dζ ∧ PDE.HasWeakGradientOn Set.univ (c.zeta n γ) Dζ) ∧
          ∀ w, c.IsWitness n γ w →
            let J := c.current n γ w
            let dom := SweepDomain.inward (1.8 * γ.radius)
            SweepInput Us Vs γ.center (1.50 * γ.radius) dom
              (activeUnion Us Vs γ.center (1.50 * γ.radius) dom J) J ∧
            (∀ᵐ x ∂volume, PDE.vecEuclideanNorm (w.dzeta x) ≤ (0.21 * γ.radius)⁻¹) ∧
            ∀ β ∈ (c.st n).labels,
              ∀ᵐ x ∂volume.restrict (eBall β.center (4 * (cRad d * β.radius))), w.dzeta x = 0) ∧
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          ∀ x, (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
            c.gAll n w x = 1 ∧ c.hAddAll kit n w x = 0)
    :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      InductionHypothesis p kit P X run (n + 1) := by
  have h1s := h1_state_succ_of_inputs h_update_a h_records_equivariant h_records_perm_equivariant
    h_records_measurable hd
  have h1e := h1_events_succ_of_inputs h_update_d hd
  have h2 := h2_succ_of_inputs h_records_and_sealing
  have h3s := h3_sigma_succ_of_inputs h_contraction_step_sigma
  have h3p := h3_pos_skew_succ_of_inputs h_update_a h_records_and_sealing h_unit_trace_solution
    h_installation_sweep_input hd
  have h3b := h3_bound_succ_of_inputs h_update_a h_records_and_sealing h_installed_fields hd
  have h4 := h4_succ_of_inputs h_records_and_sealing h_excess_next_stage
  refine ((((h1s.and h1e).and (h2.and h3s)).and ((h3p.and h3b).and h4)).and
    (h_probability_good_event.and h_moments)).mono ?_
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
