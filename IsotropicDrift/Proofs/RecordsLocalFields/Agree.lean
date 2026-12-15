/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Proofs.RecordsLocal.LocalGeometry
import IsotropicDrift.Proofs.RecordsLocal.LocalAdmission

/-!
# The data read by step `n` near `U` for two realizations of a run (Section 13)

On a run with the induction prefix, two realizations whose local inputs agree on `U^{(3T)}`,
`T = r_{n+1}`, give histories which agree near `U` in the sense of `RecordsAgree`, and the updated
pairs and the gauged coefficients `a'_t` of step `n` agree a.e. near `U`.

The proof of `reclocF_recordsAgree` repeats the private assembly of `RecordsAgree` in
`Proofs/RecordsLocal/Local.lean` (`recLoc_agree`), which that file does not export.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The sup-norm neighbourhood of an open set is open. -/
theorem reclocF_isOpen_thicken {U : Set (PDE.Vec d)} (hU : IsOpen U) (R : ℝ) :
    IsOpen (thicken R U) := by
  have h : {x : PDE.Vec d | ∃ y ∈ U, dist x y < R} = ⋃ y ∈ U, Metric.ball y R := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Metric.mem_ball, exists_prop]
  unfold thicken
  rw [h]
  exact hU.union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)

/-- Agreement of the two histories of a run on `U^{(3T)}` gives agreement of the data read by
step `n` near `U`. -/
theorem reclocF_recordsAgree {p : ConstructionParams d} (hs : RecLocScales p) {kit : Kit d}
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
  have hVopen : IsOpen V := reclocF_isOpen_thicken hU _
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

/-- The updated pairs of step `n` agree a.e. near `U` (values). -/
theorem reclocF_upd_ae {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n : ℕ} (hU : IsOpen U)
    {R : ℝ} (hag : c.AgreeOn c' (thicken R U) n) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), RecNear U R x →
      (c.upd n).rho x = (c'.upd n).rho x ∧ (c.upd n).h x = (c'.upd n).h x := by
  have h := (ae_restrict_iff' (reclocF_isOpen_thicken hU R).measurableSet).mp hag.2.1
  filter_upwards [h] with x hx hn
  have h' := hx (hn.mem_thicken le_rfl)
  exact ⟨h'.1, h'.2.2.1⟩

/-- The gauged coefficients `a'_t` of step `n` agree a.e. near `U`. -/
theorem reclocF_aNew_ae {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n : ℕ} (hU : IsOpen U)
    {R : ℝ} (hag : c.AgreeOn c' (thicken R U) n) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), RecNear U R x → c.aNew n x = c'.aNew n x := by
  have ha := (ae_restrict_iff' (reclocF_isOpen_thicken hU R).measurableSet).mp hag.2.2.1
  filter_upwards [reclocF_upd_ae hU hag, ha] with x hx ha hn
  obtain ⟨hρ, hh⟩ := hx hn
  have hax := ha (hn.mem_thicken le_rfl)
  unfold RepairCtx.aNew gaugedCoeff
  rw [hax, hρ, hh]

end IsotropicDrift.Construction

end
