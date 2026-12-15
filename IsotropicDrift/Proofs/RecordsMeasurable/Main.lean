/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Foundations.Blackwell.RecordsAgree
import IsotropicDrift.Proofs.RecordsMeasurable.StateSigma
import IsotropicDrift.Proofs.InductionStep.Sigma
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.RecordsMeasurable.StateEq
import IsotropicDrift.Proofs.RecordsMeasurable.FiniteRun
import IsotropicDrift.Proofs.RecordsMeasurable.Determined
import IsotropicDrift.Proofs.RecordsMeasurable.Inputs
import IsotropicDrift.Proofs.RecordsLocalFields.Main
import IsotropicDrift.Proofs.RecordsLocalFields.Agree
import IsotropicDrift.Proofs.RecordsLocal.LocalScales
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import IsotropicDrift.Proofs.Moments1.CoreHitScales
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.InductionStep.Scales
import IsotropicDrift.Proofs.UnitB.Prefix
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.RepairConseq.Scales

/-!
# `p.records`(v), the Borel clause (Section 4, Section 13)

`records_measurable_of_inputs` is the statement `records_measurable` from
`update_a` (statement text) and two global measurability inputs, which are the clause "hence Borel" of
Section 13 (the raw clusters, merges and tests are Borel operations) and are not derived here:

* `h_meas_state`: the state `run.state (n+1)` is measurable from `F_{m_{n+1}}(ℝ^d)` on realizations
  to the restriction σ-algebra `stateSigma univ` of the whole space;
* `h_meas_contact`: the contact event, the number of contact cores and the core hit event of a unit
  cube are `F_{m_{n+1}}(ℝ^d)`-measurable.

Everything else is proved: finiteness of the labels and pending entries meeting a bounded set
(`records_meeting_finite`), measurability of the earlier inputs from (H1) and `update_a`,
determinacy of the observables from the locality of the construction (`records_local_of_update_a`,
`RecordsAgree`), and Blackwell's theorem (`measurable_recordsInputSigma_of_agreeOn`).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem recMeas_measurableSet_iff {α : Type*} {m : MeasurableSpace α} {S : Set α} :
    MeasurableSet[m] S ↔ Measurable[m] (fun a => a ∈ S) :=
  @measurableSet_setOfPred α m (fun a => a ∈ S)

/-- **`p.records`(v), Borel clause** (Section 4, Section 13), from `update_a` and the global
measurability inputs `h_meas_state`, `h_meas_contact`. The conclusion is the statement
`records_measurable` verbatim. -/
theorem records_measurable_of_inputs (hd : 3 ≤ d)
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
    (h_meas_state :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, stateSigma univ]
          (fun ω : RealSpace d p.Lam => run.state (n + 1) ω.1))
    (h_meas_contact :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ z : Fin d → ℤ,
          MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
            {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
          Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
            (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
          MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
            {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z}) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        let m := recordsInputSigma p run (good p kit run) n (thicken (3 * p.S.r (n + 1)) U)
        @Measurable (RealSpace d p.Lam) (State d) m (stateSigma U)
            (fun ω => run.state (n + 1) ω.1) ∧
          ∀ z : Fin d → ℤ, closure (cube (latticePoint z) 1) ⊆ U →
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
            Measurable[m] (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z} := by
  have hscales : ForConstructionsK (d := d) fun p _ _ _ _ _ => RecLocScales p :=
    forConstructionsK_of_recLocScales hd fun _ hs _ _ _ _ _ => hs
  have hpar := forParameters_imp₂ forParameters_lam_le_c0 new_generation
    (R := fun p : ConstructionParams d => _ ∧ _) (fun _ a b => And.intro a b)
  have hall := ((((h_update_a.and h_meas_state).and h_meas_contact).and
    (records_local_of_update_a hd h_update_a)).and
    ((hscales.and (forConstructionsK_stepScales hd)).and
      ((forConstructionsK_of_forParameters hpar).and (records_meeting_finite hd)))).and_scales
    (fun (K : DimensionalConstants d) (α : ℝ) (S : ScaleParameters K α) =>
      ∀ n : ℕ, 500 ≤ S.r n ^ (0.2 * K.tau α) ∧
        S.r n ^ (-(2.25 * K.tau α)) < S.bigL n ^ (-(1 / 4 : ℝ)))
    (fun K α hα => eventually_core_hit_scales hα)
  refine hall.mono ?_
  rintro p kit Ω _ P X ⟨hcore, ⟨⟨⟨hupd, hmS⟩, hmC⟩, hloc⟩, ⟨hs, hsc⟩, ⟨hLam, hnew⟩, hfin⟩
    run n hrun hI U hU hUb
  have hupd' := (hupd run n (hrun.restrict (Nat.le_succ n)) hI
    (fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1)).1
  set V := thicken (3 * p.S.r (n + 1)) U with hVdef
  have hVo : IsOpen V := reclocF_isOpen_thicken hU _
  have hVb : Bornology.IsBounded V := isBounded_thicken' hUb
  have hUV : U ⊆ V := fun x hx => Or.inl hx
  have hLam0 : 0 < p.Lam := lt_of_lt_of_le one_pos hLam.1
  have key : ∀ {β : Type} [MeasurableSpace β] (f : RealSpace d p.Lam → β),
      Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] f →
      (∀ ω ω' : RealSpace d p.Lam, (RepairCtx.ofRun p (good p kit run) run ω.1).AgreeOn
        (RepairCtx.ofRun p (good p kit run) run ω'.1) V n → f ω = f ω') →
      Measurable[recordsInputSigma p run (good p kit run) n V] f := fun f hf hdet =>
    measurable_recordsInputSigma_of_agreeOn hVo hLam0 le_rfl
      (fun k hk => recMeas_states_measurable hsc hI hVo hVb hk)
      (fun k hk z _ => recMeas_events_measurable hsc hI hk z)
      (recMeas_upd_measurable hupd' hVo hVb)
      (fun k hk ω => hrun.state_representative k (by omega) ω.1)
      (fun ω => hrun.upd_representative n (Nat.lt_succ_self n) ω.1)
      (fun k hk ω => (hfin run n hrun hI V hVb k hk ω.1 ω.2).1)
      (fun k hk ω => (hfin run n hrun hI V hVb k hk ω.1 ω.2).2) hf hdet
  have hstep : ∀ ω : RealSpace d p.Lam, stepRel p kit (good p kit run) run n ω.1 :=
    fun ω => hrun.step n (Nat.lt_succ_self n) ω.1 ω.2
  have hlocal : ∀ ω ω' : RealSpace d p.Lam, (RepairCtx.ofRun p (good p kit run) run ω.1).AgreeOn
        (RepairCtx.ofRun p (good p kit run) run ω'.1) V n → _ :=
    fun ω ω' hag => hloc run n hrun hI ω.1 ω'.1 ω.2 ω'.2 U hU hUb hag
  refine ⟨?_, fun z hz => ?_⟩
  · have hmU := (hmS run n hrun hI).mono le_rfl (stateSigma_le_univ U)
    obtain ⟨hf1, hf2, hf3⟩ := measurable_stateSigma_iff'.mp hmU
    refine measurable_stateSigma_iff'.mpr ⟨key _ hf1 ?_, fun A hA => key _ (hf2 A hA) ?_,
      fun A hA => key _ (hf3 A hA) ?_⟩
    · intro ω ω' hag
      obtain ⟨-, -, -, hfld⟩ := hlocal ω ω' hag
      refine localIntegrals_eq_of_ae hU.measurableSet
        ((hfld _ _ (hstep ω).2.2.2 (hstep ω').2.2.2).mono fun x hx o => ?_)
      cases o with
      | none => exact hx.1
      | some ij => exact congrFun (congrFun hx.2 ij.1) ij.2
    · intro ω ω' hag
      obtain ⟨hl, -, -, -⟩ := hlocal ω ω' hag
      have : labelsMeeting U (run.state (n + 1) ω.1).labels =
          labelsMeeting U (run.state (n + 1) ω'.1).labels := by
        have h1 : labelsMeeting U (run.state n ω.1).labels =
            labelsMeeting U (run.state n ω'.1).labels :=
          labelsMeeting_congr_of_subset hUV (hag.1 n le_rfl).2.1
        rw [(hstep ω).2.1, (hstep ω').2.1, labelsMeeting_union, labelsMeeting_union, h1, hl]
      exact congrArg (fun S => (S ∩ A).encard) this
    · intro ω ω' hag
      obtain ⟨-, hp, -, -⟩ := hlocal ω ω' hag
      have : pendingMeeting U (run.state (n + 1) ω.1).pending =
          pendingMeeting U (run.state (n + 1) ω'.1).pending := by
        rw [(hstep ω).2.2.1, (hstep ω').2.2.1, hp]
      exact congrArg (fun S => (S ∩ A).encard) this
  · obtain ⟨hE, hN, hH⟩ := hmC run n hrun hI z
    have hA : ∀ ω ω' : RealSpace d p.Lam, (RepairCtx.ofRun p (good p kit run) run ω.1).AgreeOn
        (RepairCtx.ofRun p (good p kit run) run ω'.1) V n →
        RecordsAgree (RepairCtx.ofRun p (good p kit run) run ω.1)
          (RepairCtx.ofRun p (good p kit run) run ω'.1) U n :=
      fun ω ω' hag => reclocF_recordsAgree hs hrun hI ω.2 ω'.2 hU hag
    have hcg : ∀ ω ω' : RealSpace d p.Lam, (RepairCtx.ofRun p (good p kit run) run ω.1).AgreeOn
        (RepairCtx.ofRun p (good p kit run) run ω'.1) V n →
        contactGroups p kit run (n + 1) z ω.1 = contactGroups p kit run (n + 1) z ω'.1 :=
      fun ω ω' hag =>
        (hA ω ω' hag).contact_groups_eq (K := closure (cube (latticePoint z) 1)) hz
    have hgeo : ∀ ω : RealSpace d p.Lam, 8 ≤ n →
        ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).admitted n, ∀ co ∈ groupCores γ,
          (closure (cube (latticePoint z) 1) ∩ eBall co.center (3.65 * co.radius)).Nonempty →
          (closure (cube (latticePoint z) 1) ∩ repairBall γ).Nonempty := by
      intro ω hn γ hγ co hco hit
      have hH2 := (hI n le_rfl).h2 ω.1 ω.2
      exact core_hit_meets_repairBall (by omega) (RepairCtx.ofRun p (good p kit run) run ω.1) n
        (hnew (RepairCtx.ofRun p (good p kit run) run ω.1) rfl n hn hH2.1 hH2.2).1
        (hcore n).1 (hcore n).2 hγ hco hit
    refine ⟨recMeas_measurableSet_iff.mpr (key _ (recMeas_measurableSet_iff.mp hE) ?_),
      key _ hN ?_, recMeas_measurableSet_iff.mpr (key _ (recMeas_measurableSet_iff.mp hH) ?_)⟩
    · intro ω ω' hag
      change (contactGroups p kit run (n + 1) z ω.1).Nonempty =
        (contactGroups p kit run (n + 1) z ω'.1).Nonempty
      rw [hcg ω ω' hag]
    · intro ω ω' hag
      unfold contactCores
      rw [hcg ω ω' hag]
    · intro ω ω' hag
      refine propext (and_congr_right fun h9 => ?_)
      exact (hA ω ω' hag).core_hit_iff (K := closure (cube (latticePoint z) 1)) hz (s := 3.65)
        (hgeo ω (by omega)) (hgeo ω' (by omega))

end IsotropicDrift.Construction

end
