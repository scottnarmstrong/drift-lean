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
import IsotropicDrift.Proofs.RecordsLocalFields.Agree
import IsotropicDrift.Proofs.RecordsLocalFields.Enlargement
import IsotropicDrift.Proofs.RecordsLocalFields.Group
import IsotropicDrift.Proofs.RecordsLocal.Local
import IsotropicDrift.Proofs.RecordsLocal.LocalScales
import IsotropicDrift.Proofs.UnitClose.Unit
import IsotropicDrift.Proofs.SweepInstall.Input
import IsotropicDrift.Proofs.SweepInstall.CutoffsSweep
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `p.records`(v), locality (Section 4, Section 13), conditional on `p.update`(a)

On a run with the induction prefix, the output of step `n` on a bounded open set `U` depends only
on the inputs on `U^{(3T)}`, `T = r_{n+1}`: the labels and pending entries meeting `U`, the records
of date `n` meeting `U`, and the installed fields a.e. on `U`.

`records_local_of_update_a` is the statement `records_local` with the
additional hypothesis `update_a` (statement text), which gives existence and uniqueness of the
unit-trace solutions (`l.unit`). The first three clauses are the library `records_labels_local`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem reclocF_runUpTo_pred {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (h : IsRunUpTo p kit P X run (n + 1)) : IsRunUpTo p kit P X run n where
  state_zero := h.state_zero
  sigma_zero := h.sigma_zero
  sigma_succ := fun m hm => h.sigma_succ m (hm.trans (Nat.lt_succ_self n))
  step := fun m hm => h.step m (hm.trans (Nat.lt_succ_self n))
  off := fun m hm => h.off m (hm.trans (Nat.lt_succ_self n))
  state_representative := fun m hm => h.state_representative m (hm.trans (Nat.le_succ n))
  upd_representative := fun m hm => h.upd_representative m (hm.trans (Nat.lt_succ_self n))

/-- **`p.records`(v), locality: the installed fields** (Section 13). The hypotheses are those of the
statement `records_local` together with `update_a` (statement text); the conclusion is its clause on the
installed pairs: any two installations of step `n` in the two realizations agree a.e. on `U`. -/
theorem records_fields_local_of_update_a (hd : 3 ≤ d)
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
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff))) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω ω' : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let c' := RepairCtx.ofRun p (good p kit run) run ω'
        ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
          c.AgreeOn c' (thicken (3 * p.S.r (n + 1)) U) n →
          ∀ next next' : FieldPair d, c.InstallRel kit n next → c'.InstallRel kit n next' →
            ∀ᵐ x ∂volume.restrict U, next.rho x = next'.rho x ∧ next.h x = next'.h x := by
  obtain ⟨cS, -, C, hunit⟩ := unit_trace_solution_of_update_a hd h_update_a
  have hscales : ForConstructionsK (d := d) fun p _ _ _ _ _ => RecLocScales p :=
    forConstructionsK_of_recLocScales hd fun _ hs _ _ _ _ _ => hs
  have hpar := forParameters_imp₂ (forParameters_imp₂ (repair_cutoffs_sweep (d := d))
    new_generation (R := fun p => _ ∧ _) (fun _ a b => And.intro a b))
    (reclocF_enlargement_local hd) (R := fun p => _ ∧ _) (fun _ a b => And.intro a b)
  refine ForConstructionsK.mono (hscales.and (hunit.and ((installation_sweep_input hd).and
    ((forConstructionsK_cShell_ge cS).and ((forConstructionsK_standing hd).and
    (forConstructionsK_of_forParameters hpar)))))) ?_
  rintro p kit Ω _ P X ⟨hs, hunit, hsweep, hcS, ⟨κ, hkit, hstand⟩, ⟨hcut, hnew⟩, henl⟩
    run n hRun hInd ω ω' hω hω' c c' U hU _ hag next next' hnext hnext'
  have A : RecordsAgree c c' U n := reclocF_recordsAgree hs hRun hInd hω hω' hU hag
  refine A.reclocF_install_agree hU kit (reclocF_upd_ae hU hag) (fun hn γ hγ hm w w' hw hw' => ?_)
    hnext hnext'
  have hRunN := reclocF_runUpTo_pred hRun
  have hstep : ∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω :=
    fun ω hω => (hRun.step n (Nat.lt_succ_self n) ω hω).1
  have hH := (hInd n le_rfl).h2 ω hω
  have hH' := (hInd n le_rfl).h2 ω' hω'
  obtain ⟨hpair, hγcut⟩ := hcut c rfl n hn hH.1 hH.2
  obtain ⟨hpair', -⟩ := hcut c' rfl n hn hH'.1 hH'.2
  have hγ' : γ ∈ c'.admitted n := A.reclocF_admitted hn hγ hm
  exact A.reclocF_group_agree hn kit hkit.2.2.2.2.2.1 hstand (henl n)
    (hnew c rfl n hn hH.1 hH.2).1 (hnew c' rfl n hn hH'.1 hH'.2).1 hγ hm
    (reclocF_aNew_ae hU hag)
    (hunit hcS run n hn hRunN hInd hstep ω' hω' c' rfl γ hγ').2.1
    hpair hpair' (hγcut γ hγ).2.2.2.2 hw hw'
    (((hsweep run n hn hRunN hInd hstep ω hω).1 γ hγ).2 w hw).1

/-- **`p.records`(v), locality** (Section 4, Section 13), from `update_a` (statement text): the conclusion is
the statement `records_local` verbatim. -/
theorem records_local_of_update_a (hd : 3 ≤ d)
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
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff))) :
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
            ∀ᵐ x ∂volume.restrict U, next.rho x = next'.rho x ∧ next.h x = next'.h x := by
  refine ForConstructionsK.mono ((records_labels_local hd).and
    (records_fields_local_of_update_a hd h_update_a)) ?_
  intro p kit Ω _ P X ⟨hlab, hfld⟩ run n hRun hInd ω ω' hω hω' c c' U hU hUb hag
  obtain ⟨h1, h2, h3⟩ := hlab run n hRun hInd ω ω' hω hω' U hU hUb hag
  exact ⟨h1, h2, h3, hfld run n hRun hInd ω ω' hω hω' U hU hUb hag⟩

end IsotropicDrift.Construction

end
