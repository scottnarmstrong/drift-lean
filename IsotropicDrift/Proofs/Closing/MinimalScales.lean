/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.LocalComp
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Proofs.Cover.Main
import IsotropicDrift.Proofs.Closing.Induction
import IsotropicDrift.Proofs.Closing.Contact
import IsotropicDrift.Proofs.Closing.ProbabilityGoodEvent

/-!
# Proposition `p.cover`

`minimal_scales_of_open`: the statement `minimal_scales` from statements which are proved elsewhere in the library.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `minimal_scales` (statement text) from the statements `update_a`, `update_c`, `update_d`, `records_and_sealing`, `records_equivariant`, `records_perm_equivariant`, `records_measurable`, `installed_fields`, `moments`. -/
theorem minimal_scales_of_open (hd : 3 ≤ d)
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
    (h_update_c :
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
    :
    ForConstructionsScaleConstK (ℝ × (ℝ → ℝ × ℝ × ℝ))
      fun cst p kit _ _ P X =>
      ∀ b, IsDriftLimit P (fun m ω => (X ω).b m) b →
      ∀ run : Run d, IsRun p kit P X run →
      ∀ RD R₀ c C : ℝ, cst.2 RD = (R₀, c, C) →
      RD ≤ R₀ ∧ 1 ≤ R₀ ∧ 0 < c ∧
      ∃ Xbd Xs : _ → ℝ≥0∞, Measurable Xbd ∧ Measurable Xs ∧
        (∀ ω, ENNReal.ofReal R₀ ≤ Xbd ω ∧ Xbd ω ≤ Xs ω) ∧
        -- (i)
        (∀ R : ℝ, 1 ≤ R →
          P {ω | ENNReal.ofReal R < Xbd ω} ≤
              ENNReal.ofReal (C * Real.exp (-c * Real.log R ^ 2)) ∧
            P {ω | ENNReal.ofReal R < Xs ω} ≤
              ENNReal.ofReal (C * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
        -- (ii)
        ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
          let st := run.state (p.S.stage m) (X ω)
          (Xbd ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) →
            StructureBoundsAt p.S cst.1 (X ω).a (b ω) (run.sigma (p.S.stage m)) st.fields.rho
              st.fields.drho st.fields.h st.fields.dh st.labels m) ∧
          (Xs ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) →
            StructureBounds p.S cst.1 (X ω).a (b ω) (p.S.stage m) (run.sigma (p.S.stage m))
              st.fields.rho st.fields.drho st.fields.h st.fields.dh st.labels m ∅ ∧
            ∃ l : ℕ, (3 : ℝ) ^ l ≤ 2 * (3 : ℝ) ^ (p.K.tau p.α * m / 2) ∧ l ≤ m ∧
              ∀ z : Fin d → ℤ,
                let Q := cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l)
                Q ⊆ triadicCube d m →
                |(⨍ x in Q, st.fields.rho x) - meanDensity P X run (p.S.stage m)| ≤
                    (3 : ℝ) ^ (-(p.K.tau p.α ^ 2 * m / 4)) ∧
                  (⨍ x in Q, st.fields.rho x ^ 2) ≤ 9) :=
  minimal_scales_of_inputs hd (h_induction := induction_of_open hd h_update_a h_update_c h_update_d h_records_and_sealing h_records_equivariant h_records_perm_equivariant h_records_measurable h_installed_fields h_moments)
    (h_contact := contact_of_open hd h_update_a h_records_and_sealing h_records_measurable)
    (h_update_a := h_update_a) (h_records_and_sealing := h_records_and_sealing)
    (h_probability_good_event := probability_good_event_of_open hd h_update_d)

end IsotropicDrift.Construction

end
