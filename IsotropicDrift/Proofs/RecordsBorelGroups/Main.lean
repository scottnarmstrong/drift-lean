/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.Events
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.RecordsDefs
import IsotropicDrift.Proofs.RecordsBorelGroups.RunData
import IsotropicDrift.Proofs.RecordsMeasurable.Main
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `p.records`(v), the Borel clause for the repair groups and the contact events (Section 13)

* `rbg_contact_measurable_of_upd_local`: the contact event, the number of contact cores and the
  core hit event of every unit cube are `F_{m_{n+1}}(ℝ^d)`-measurable along a run.  This is the
  input `h_meas_contact` of `records_measurable_of_inputs`; the only input about the update is
  that the updated pairs are local at level `m_{k+1}` (a clause of `p.update`).
* `rbg_contact_measurable`: the same from the text of `update_a`.
* `rbg_records_measurable_of_state`: `p.records`(v) from `update_a` and the measurability of the
  state alone.
* `rbg_repair_groups_of_upd_local`: the measurable listing of the records, cores, candidates and
  repair groups of every stage, for the installation (Section 13).
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {d : ℕ}

/-- The updated pairs of the steps `k ≤ n` are local at level `m_{k+1}`, from the corresponding
clause for a run through stage `k`. -/
private theorem upd_local_of_prefix {p : ConstructionParams d} {kit : Kit d} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (h : ∀ k, IsRunUpTo p kit P X run k → (∀ i ≤ k, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run k ω) →
      IsLocalFieldPair p.Lam (p.S.m (k + 1)) (9 * p.S.r (k + 1)) (run.upd k))
    (hrun : IsRunUpTo p kit P X run (n + 1))
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i) :
    ∀ k ≤ n, IsLocalFieldPair p.Lam (p.S.m (k + 1)) (9 * p.S.r (k + 1)) (run.upd k) :=
  fun k hk => h k (hrun.restrict (by omega)) (fun i hi => hI i (hi.trans hk))
    fun ω hω => (hrun.step k (by omega) ω hω).1

/-- **The measurable listing of the repair groups** (Section 13): for every stage
`m ≤ n` of a run, the records, cores, candidates and groups are listed by countably many
`F_{m_{n+1}}(ℝ^d)`-measurable maps, and admission of the `g`-th group is an event. -/
theorem rbg_repair_groups_of_upd_local (hd : 3 ≤ d)
    (h_upd : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ m ≤ n,
        let : MeasurableSpace (RealSpace d p.Lam) :=
          realSigmaOn p.Lam (p.S.m (n + 1)) univ
        let c : RealSpace d p.Lam → RepairCtx d :=
          fun ω => RepairCtx.ofRun p (good p kit run) run ω.1
        RbgData p c n ∧
        ∃ (R : RbgRecords c n) (St : RbgStage R m fun ω => (c ω).activeAfter m),
          (∀ j, Measurable fun ω => j ∈ R.S ω ∧ R.q j ω ∈ (c ω).activeAfter m) ∧
          (∀ g, Measurable fun ω => g ∈ St.groups.S ω ∧
            St.group g ω ∈ (c ω).admitted m) ∧
          (∀ ω, (c ω).admitted m = (fun g => St.group g ω) ''
            {g | g ∈ St.groups.S ω ∧ St.group g ω ∈ (c ω).admitted m}) ∧
          ∀ ω, InjOn (fun g => St.group g ω)
            {g | g ∈ St.groups.S ω ∧ St.group g ω ∈ (c ω).admitted m} := by
  refine (h_upd.and (rbg_data_of_run hd)).mono ?_
  intro p kit Ω _ P X ⟨hupd, hdata⟩ run n hrun hI m hm
  have H := hdata run n hrun hI (upd_local_of_prefix (fun k => hupd run k) hrun hI)
  let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
  exact ⟨H, rbg_exists_repair_groups hd H hm⟩

/-- **The contact event, the number of contact cores and the core hit event are Borel**
(Section 13, Section 14): the input `h_meas_contact` of `records_measurable_of_inputs`, from the
locality of the updated pairs. -/
theorem rbg_contact_measurable_of_upd_local (hd : 3 ≤ d)
    (h_upd : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ z : Fin d → ℤ,
        MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
        MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z} := by
  refine (h_upd.and (rbg_data_of_run hd)).mono ?_
  intro p kit Ω _ P X ⟨hupd, hdata⟩ run n hrun hI z
  have H := hdata run n hrun hI (upd_local_of_prefix (fun k => hupd run k) hrun hI)
  let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
  have hQ : IsOpen (cube (latticePoint z) 1) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  obtain ⟨h1, h2, h3⟩ := rbg_measurable_contact hd H hQ
  exact ⟨measurableSet_setOfPred.2 h1, h2, measurableSet_setOfPred.2 h3⟩

/-- **The input `h_meas_contact`** of `records_measurable_of_inputs`, from the text of
`update_a`. -/
theorem rbg_contact_measurable (hd : 3 ≤ d)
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
      ∀ z : Fin d → ℤ,
        MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
        MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z} :=
  rbg_contact_measurable_of_upd_local hd (h_update_a.mono
    fun _ _ _ _ _ _ h run n hr hI hu => (h run n hr hI hu).1)

/-- **`p.records`(v), Borel clause** from `update_a` and the measurability of the state: the
conclusion of `records_measurable_of_inputs` with `h_meas_contact` discharged. -/
theorem rbg_records_measurable_of_state (hd : 3 ≤ d)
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
          (fun ω : RealSpace d p.Lam => run.state (n + 1) ω.1)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        let m := recordsInputSigma p run (good p kit run) n (thicken (3 * p.S.r (n + 1)) U)
        @Measurable (RealSpace d p.Lam) (State d) m (stateSigma U)
            (fun ω => run.state (n + 1) ω.1) ∧
          ∀ z : Fin d → ℤ, closure (cube (latticePoint z) 1) ⊆ U →
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
            Measurable[m] (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z} :=
  records_measurable_of_inputs hd h_update_a h_meas_state
    (rbg_contact_measurable hd h_update_a)

end IsotropicDrift.Proofs.RecordsBorelGroups

end
