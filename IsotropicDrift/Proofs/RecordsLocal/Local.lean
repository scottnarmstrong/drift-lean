/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.RecordsLocal.LocalAdmission
import IsotropicDrift.Proofs.RecordsLocal.LocalScales

/-!
# `p.records`(v): the reach of the labels, the pending family and the records (Section 13)

On a run with the induction prefix, the new labels, the pending entries and the records of date
`n` meeting a bounded open set `U` depend only on the inputs on `U^{(3T)}`, `T = r_{n+1}`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem recLoc_isOpen_thicken {U : Set (PDE.Vec d)} (hU : IsOpen U) (R : ℝ) :
    IsOpen (thicken R U) := by
  have h : {x : PDE.Vec d | ∃ y ∈ U, dist x y < R} = ⋃ y ∈ U, Metric.ball y R := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Metric.mem_ball, exists_prop]
  unfold thicken
  rw [h]
  exact hU.union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)

/-- Agreement of the two histories of a run on `U^{(3T)}` gives agreement of the data read by
step `n` near `U`. -/
private theorem recLoc_agree {p : ConstructionParams d} (hs : RecLocScales p) {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d}
    {n : ℕ} (hRun : IsRunUpTo p kit P X run (n + 1))
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω ω' : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hω' : InRealizationSpace p.Lam ω')
    {U : Set (PDE.Vec d)} (hU : IsOpen U)
    (hag : (RepairCtx.ofRun p (good p kit run) run ω).AgreeOn
      (RepairCtx.ofRun p (good p kit run) run ω') (thicken (3 * p.S.r (n + 1)) U) n) :
    RecordsAgree (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run ω') U n := by
  set V := thicken (3 * p.S.r (n + 1)) U with hV
  have hVopen : IsOpen V := recLoc_isOpen_thicken hU _
  have hmem (x : PDE.Vec d) (hx : RecNear U (3 * p.S.r (n + 1)) x) : x ∈ V :=
    hx.mem_thicken le_rfl
  have hadm (ω : Realization d) (hω : InRealizationSpace p.Lam ω) (h : ℕ) (hh : h ≤ n) :
      IsAdmissibleHierarchy p.S h (run.state h ω).labels :=
    ((hInd h hh).h2 ω hω).1
  have hrun (ω : Realization d) (hω : InRealizationSpace p.Lam ω) (m : ℕ) (hm : m + 1 ≤ n) :
      (run.state (m + 1) ω).pending =
        (RepairCtx.ofRun p (good p kit run) run ω).pendingNext m :=
    (hRun.step m (by omega) ω hω).2.2.1
  refine
    { p := rfl
      scales := hs
      labels := fun h hh β hβ => ?_
      pending := fun h hh e he => ?_
      good := fun h hh y hy => (hag.1 h hh).2.2.2 y (hmem _ hy)
      rho := fun h hh x hx => ?_
      eNew := ?_
      adm := hadm ω hω
      adm' := hadm ω' hω'
      count := ((hInd n le_rfl).h2 ω hω).2
      count' := ((hInd n le_rfl).h2 ω' hω').2
      run := hrun ω hω
      run' := hrun ω' hω' }
  · have hl : labelsMeeting V (run.state h ω).labels =
        labelsMeeting V (run.state h ω').labels := (hag.1 h hh).2.1
    have hmeet (H : Set (Label d)) (hH : IsAdmissibleHierarchy p.S h H) (hβH : β ∈ H) :
        β ∈ labelsMeeting V H := by
      refine ⟨hβH, β.center, ?_, hmem _ hβ⟩
      change PDE.vecEuclideanNorm (β.center - β.center) < β.radius
      rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact (hH.1.1 β hβH).1
    constructor
    · intro hb
      have h' := hl ▸ hmeet _ (hadm ω hω h hh) hb
      exact h'.1
    · intro hb
      have h' := hl.symm ▸ hmeet _ (hadm ω' hω' h hh) hb
      exact h'.1
  · have hl : pendingMeeting V (run.state h ω).pending =
        pendingMeeting V (run.state h ω').pending := (hag.1 h hh).2.2.1
    obtain ⟨x, hx, hxn⟩ := he
    have hne : (eBall e.baseCenter e.baseRadius ∩ V).Nonempty := ⟨x, hx, hmem _ hxn⟩
    constructor
    · intro hp
      have h' : e ∈ pendingMeeting V (run.state h ω).pending := ⟨hp, hne⟩
      rw [hl] at h'
      exact h'.1
    · intro hp
      have h' : e ∈ pendingMeeting V (run.state h ω').pending := ⟨hp, hne⟩
      rw [← hl] at h'
      exact h'.1
  · have hae : (fun x => (run.state h ω).fields.rho x) =ᵐ[volume.restrict V]
        fun x => (run.state h ω').fields.rho x :=
      (hag.1 h hh).1.mono fun x hx => hx.1
    exact Measure.eqOn_open_of_ae_eq hae hVopen
      (hRun.state_representative h (by omega) ω).1.continuousOn
      (hRun.state_representative h (by omega) ω').1.continuousOn (hmem x hx)
  · have h1 : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ V →
        (run.upd n ω).rho x = (run.upd n ω').rho x ∧
        (run.upd n ω).drho x = (run.upd n ω').drho x ∧
        (run.upd n ω).h x = (run.upd n ω').h x ∧
        ∀ i j, (run.upd n ω).dh i j x = (run.upd n ω').dh i j x :=
      (ae_restrict_iff' hVopen.measurableSet).mp hag.2.1
    have h2 : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ V → ω.a x = ω'.a x :=
      (ae_restrict_iff' hVopen.measurableSet).mp hag.2.2.1
    have h3 : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ V →
        ω.b (p.S.m (n + 1)) x = ω'.b (p.S.m (n + 1)) x :=
      (ae_restrict_iff' hVopen.measurableSet).mp (hag.2.2.2 _ le_rfl)
    filter_upwards [h1, h2, h3] with x h1 h2 h3 hx
    have hxV := hmem x hx
    obtain ⟨hρ, hdρ, _, hdh⟩ := h1 hxV
    funext j
    change PDE.matVecMul (ω.a x).transpose ((run.upd n ω).drho x) j +
        (run.upd n ω).rho x * ω.b (p.S.m (n + 1)) x j - ∑ i, (run.upd n ω).dh i j x i =
      PDE.matVecMul (ω'.a x).transpose ((run.upd n ω').drho x) j +
        (run.upd n ω').rho x * ω'.b (p.S.m (n + 1)) x j - ∑ i, (run.upd n ω').dh i j x i
    simp only [h2 hxV, h3 hxV, hρ, hdρ, hdh]

/-- **`p.records`(v), locality: labels, pending family and records** (Section 13). The hypotheses are
those of the statement `records_local`; the conclusion is its
`labelsMeeting`, `pendingMeeting` and `recordsOfDate` clauses. -/
theorem records_labels_local (hd : 3 ≤ d) :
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
            {q ∈ c'.recordsOfDate n | (c'.cluster q ∩ U).Nonempty} := by
  refine forConstructionsK_of_recLocScales hd ?_
  intro p hs kit Ω _ P X run n hRun hInd ω ω' hω hω' c c' U hU _ hag
  exact (recLoc_agree hs hRun hInd hω hω' hU hag).meeting_eq

end IsotropicDrift.Construction

end
