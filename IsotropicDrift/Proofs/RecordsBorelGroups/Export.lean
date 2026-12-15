/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.GeometryInterface
import IsotropicDrift.Proofs.RecordsBorelGroups.Events
import IsotropicDrift.Proofs.RecordsBorelGroups.Activity
import IsotropicDrift.Proofs.RecordsBorelGroups.StateMarks
import IsotropicDrift.Proofs.RecordsBorelGroups.HierarchyCover
import IsotropicDrift.Proofs.RecordsBorelGroups.RunData
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Probability.GoodEvent

/-!
# Exports for the installation: the repair groups and the marks of the next state (Section 13)

In plain form, for a run satisfying the induction hypothesis through stage `n`, with the updated
pairs local at level `m_{k+1}`, and with respect to `F_{m_{n+1}}(ℝ^d)` on realizations:

* `rbg_admitted_listing`: an injective measurable listing of the groups admitted at step `n`,
  with measurable centres and radii, measurable cutoffs `θ_γ`, the members of each group (the
  candidates) and the cores of each candidate;
* `rbg_distN_measurable`: the stage quotient distance is jointly measurable;
* `rbg_mask_measurable`: the masks `𝒫_m^-`, `m ≤ n`, are random open sets;
* `rbg_state_marks_measurable`: the labels and the pending family of `run.state (n+1)` are
  measurable random configurations.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {d : ℕ}

private theorem rbg_listed_union_labels {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → Set (Label d)} (hX : RbgListed X) (hY : RbgListed Y) :
    RbgListed fun ω => X ω ∪ Y ω := by
  have : Nonempty (Label d) := ⟨⟨0, 0, 0⟩⟩
  obtain ⟨ℓ, S, hℓ, hS, -, himg⟩ := hX
  obtain ⟨ℓ', S', hℓ', hS', -, himg'⟩ := hY
  let m : ℕ ⊕ ℕ → Ω → Label d := Sum.elim ℓ ℓ'
  have hm : ∀ i, Measurable (m i) := by
    rintro (i | i)
    · exact hℓ i
    · exact hℓ' i
  have ht : Measurable (Label.toTuple (d := d)) := comap_measurable _
  refine rbg_listed_of_family_eq (ℓ := m)
    (S := fun ω => {i | Sum.elim (fun j => j ∈ S ω) (fun j => j ∈ S' ω) i}) hm
    (fun i => by
      rcases i with i | i
      · exact hS i
      · exact hS' i)
    (fun i k ω => (m i ω).center = (m k ω).center ∧ (m i ω).radius = (m k ω).radius ∧
      (m i ω).generation = (m k ω).generation)
    (fun i k => ?_) (fun ω i _ k _ => ?_) fun ω => ?_
  · have h1 := fun j => measurable_fst.comp (ht.comp (hm j))
    have h2 := fun j => measurable_fst.comp (measurable_snd.comp (ht.comp (hm j)))
    have h3 := fun j => measurable_snd.comp (measurable_snd.comp (ht.comp (hm j)))
    exact ((h1 i).eq (h1 k)).and (((h2 i).eq (h2 k)).and ((h3 i).eq (h3 k)))
  · generalize m i ω = a
    generalize m k ω = b
    cases a
    cases b
    simp only [Label.mk.injEq]
  · rw [← himg ω, ← himg' ω]
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨i | i, hi, rfl⟩
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨Sum.inl i, hi, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨Sum.inr i, hi, rfl⟩

private theorem upd_local_of_run {p : ConstructionParams d} {kit : Kit d} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (h : ∀ k, IsRunUpTo p kit P X run k → (∀ i ≤ k, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run k ω) →
      IsLocalFieldPair p.Lam (p.S.m (k + 1)) (9 * p.S.r (k + 1)) (run.upd k))
    (hrun : IsRunUpTo p kit P X run (n + 1))
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i) :
    ∀ k ≤ n, IsLocalFieldPair p.Lam (p.S.m (k + 1)) (9 * p.S.r (k + 1)) (run.upd k) :=
  fun k hk => h k (hrun.restrict (by omega)) (fun i hi => hI i (hi.trans hk))
    fun ω hω => (hrun.step k (by omega) ω hω).1

/-- **The admitted repair groups of step `n` are measurably listed**, with their cutoffs,
members and cores (Section 13). -/
theorem rbg_admitted_listing (hd : 3 ≤ d)
    (h_upd : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        let : MeasurableSpace (RealSpace d p.Lam) :=
          realSigmaOn p.Lam (p.S.m (n + 1)) univ
        let c : RealSpace d p.Lam → RepairCtx d :=
          fun ω => RepairCtx.ofRun p (good p kit run) run ω.1
        ∃ (γ : ℕ → RealSpace d p.Lam → GroupBall d) (S : RealSpace d p.Lam → Set ℕ)
          (α : ℕ → RealSpace d p.Lam → CandBall d) (M : ℕ → RealSpace d p.Lam → Set ℕ)
          (κ : ℕ → RealSpace d p.Lam → CoreBall d) (K : ℕ → RealSpace d p.Lam → Set ℕ),
          -- the groups
          (∀ g, MeasurableSet {ω | g ∈ S ω}) ∧
          (∀ g, Measurable fun ω => (γ g ω).center) ∧
          (∀ g, Measurable fun ω => (γ g ω).radius) ∧
          (∀ ω, InjOn (fun g => γ g ω) (S ω)) ∧
          (∀ ω, (fun g => γ g ω) '' S ω = (c ω).admitted n) ∧
          (∀ g, ∃ θ : RealSpace d p.Lam × PDE.Vec d → ℝ, Measurable θ ∧
            ∀ ω, g ∈ S ω → ∀ x, (c ω).theta n (γ g ω) x = θ (ω, x)) ∧
          -- the members of a group
          (∀ g a, MeasurableSet {ω | a ∈ M g ω}) ∧
          (∀ a, Measurable fun ω => (α a ω).center) ∧
          (∀ a, Measurable fun ω => (α a ω).radius) ∧
          (∀ ω, ∀ g ∈ S ω, (M g ω).Finite ∧ InjOn (fun a => α a ω) (M g ω) ∧
            (γ g ω).ancestry = (fun a => α a ω) '' M g ω) ∧
          -- the cores of a member
          (∀ a k, MeasurableSet {ω | k ∈ K a ω}) ∧
          (∀ k, Measurable fun ω => (κ k ω).center) ∧
          (∀ k, Measurable fun ω => (κ k ω).radius) ∧
          ∀ ω, ∀ g ∈ S ω, ∀ a ∈ M g ω, (K a ω).Finite ∧ InjOn (fun k => κ k ω) (K a ω) ∧
            (α a ω).ancestry = (fun k => κ k ω) '' K a ω := by
  refine (h_upd.and (rbg_data_of_run hd)).mono ?_
  intro p kit Ω _ P X ⟨hupd, hdata⟩ run n hrun hI
  have H := hdata run n hrun hI (upd_local_of_run (fun k => hupd run k) hrun hI)
  let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
  obtain ⟨R, St, -, hadm, himg, hinj⟩ := rbg_exists_repair_groups hd H le_rfl
  refine ⟨St.group, fun ω => {g | g ∈ St.groups.S ω ∧
      St.group g ω ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).admitted n},
    St.cand, fun g ω => St.groups.M g ω, St.core, fun a ω => St.cands.M a ω,
    fun g => measurableSet_setOfPred.2 (hadm g), St.groups.hc, St.groups.hr, hinj,
    fun ω => (himg ω).symm,
    fun g => ⟨St.thetaIdx p g, St.measurable_thetaIdx H le_rfl g,
      fun ω hg x => St.theta_eq H hg.1 x⟩,
    fun g a => measurableSet_setOfPred.2 (St.groups.hM g a), St.cands.hc, St.cands.hr,
    fun ω g hg => ⟨St.members_finite hg.1,
      (St.cand_injOn ω).mono (St.members_subset hg.1), rfl⟩,
    fun a k => measurableSet_setOfPred.2 (St.cands.hM a k), St.cores.hc, St.cores.hr,
    fun ω g hg a ha => ?_⟩
  have haS := St.members_subset hg.1 ha
  exact ⟨(St.cands_good ω a haS).2.1, (St.core_injOn ω).mono (St.cands_good ω a haS).1, rfl⟩

/-- **The stage quotient distance is jointly measurable** along a run (Section 7). -/
theorem rbg_distN_measurable (hd : 3 ≤ d)
    (h_upd : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        let : MeasurableSpace (RealSpace d p.Lam) :=
          realSigmaOn p.Lam (p.S.m (n + 1)) univ
        Measurable fun q : RealSpace d p.Lam × PDE.Vec d × PDE.Vec d =>
          distN p (run.state n q.1.1).labels q.2.1 q.2.2 := by
  refine (h_upd.and (rbg_data_of_run hd)).mono ?_
  intro p kit Ω _ P X ⟨hupd, hdata⟩ run n hrun hI
  have H := hdata run n hrun hI (upd_local_of_run (fun k => hupd run k) hrun hI)
  let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
  exact rbg_measurable_distN H le_rfl

/-- **The mask `𝒫_n^-` is a random open set** along a run (Section 13). -/
theorem rbg_mask_measurable (hd : 3 ≤ d)
    (h_upd : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ m ≤ n,
        (∀ ω : RealSpace d p.Lam,
          IsOpen ((RepairCtx.ofRun p (good p kit run) run ω.1).mask m)) ∧
        ∀ x : PDE.Vec d, MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          {ω : RealSpace d p.Lam |
            x ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).mask m} := by
  refine (h_upd.and (rbg_data_of_run hd)).mono ?_
  intro p kit Ω _ P X ⟨hupd, hdata⟩ run n hrun hI m hm
  have H := hdata run n hrun hI (upd_local_of_run (fun k => hupd run k) hrun hI)
  let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
  obtain ⟨R, St, hA, -⟩ := rbg_exists_repair_groups hd H hm
  have h := rbg_open_mask H hm hA (rbg_activeAfter_listed R hm)
  exact ⟨h.1, fun x => measurableSet_setOfPred.2 (h.2 x)⟩

/-- **The labels and the pending family of `run.state (n+1)` are measurable random
configurations** (Section 13). -/
theorem rbg_state_marks_measurable (hd : 3 ≤ d)
    (h_upd : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, configSigma (Label d)]
          (fun ω : RealSpace d p.Lam => (run.state (n + 1) ω.1).labels) ∧
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, configSigma (PendingEntry d)]
          (fun ω : RealSpace d p.Lam => (run.state (n + 1) ω.1).pending) := by
  refine (h_upd.and (rbg_data_of_run hd)).mono ?_
  intro p kit Ω _ P X ⟨hupd, hdata⟩ run n hrun hI
  have H := hdata run n hrun hI (upd_local_of_run (fun k => hupd run k) hrun hI)
  have hd0 : 0 < d := by omega
  let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
  obtain ⟨R, St, hA, -⟩ := rbg_exists_repair_groups hd H le_rfl
  have hstep : ∀ ω : RealSpace d p.Lam, stepRel p kit (good p kit run) run n ω.1 :=
    fun ω => hrun.step n (Nat.lt_succ_self n) ω.1 ω.2
  have hnew := St.listed_newLabels hd0 H le_rfl
  have hpend := St.listed_pendingNext hd0 H le_rfl hA (rbg_activeAfter_listed R le_rfl)
  have hlab := rbg_listed_union_labels (H.labels n le_rfl) hnew
  constructor
  · have he : (fun ω : RealSpace d p.Lam => (run.state (n + 1) ω.1).labels) = fun ω =>
        ((RepairCtx.ofRun p (good p kit run) run ω.1).st n).labels ∪
          (RepairCtx.ofRun p (good p kit run) run ω.1).newLabels n := by
      funext ω
      exact (hstep ω).2.1
    rw [he]
    exact rbg_measurable_config_of_listed hlab
  · have he : (fun ω : RealSpace d p.Lam => (run.state (n + 1) ω.1).pending) = fun ω =>
        (RepairCtx.ofRun p (good p kit run) run ω.1).pendingNext n := by
      funext ω
      exact (hstep ω).2.2.1
    rw [he]
    exact rbg_measurable_config_of_listed hpend

end IsotropicDrift.Proofs.RecordsBorelGroups

end
