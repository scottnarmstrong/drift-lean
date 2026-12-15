/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Proofs.RecordsLocal.LocalGeometry
import IsotropicDrift.Proofs.UpdateRecords.Scales

/-!
# Agreement of two histories on a set, without the update of step `n` (Section 11)

`RepairCtx.AgreeBelow c c' V n` is `RepairCtx.AgreeOn` without the clause on `c.upd n`: the states
`k ≤ n` agree on `V` (fields almost everywhere, labels and pending entries meeting `V`), the good
events at lattice points of `V`, and `a`, `b_m`, `m ≤ m_n`, almost everywhere on `V`.

`MaskAgree c c' W R n` is the pointwise form used by the proofs: the data of both histories read
by the mask at step `n` agree within sup distance `R` of `W`. It follows from `AgreeBelow` on
`W^{(R)}` for two realizations of a run (`maskAgree_of_agreeBelow`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The two histories agree on `V` below the update of step `n`: states through `n`, good events
through `n`, and `a`, `b_m` for `m ≤ m_n`. This is `RepairCtx.AgreeOn` without the update
clause and with `m ≤ m_n` in place of `m ≤ m_{n+1}`. -/
@[expose] def RepairCtx.AgreeBelow (c c' : RepairCtx d) (V : Set (PDE.Vec d)) (n : ℕ) : Prop :=
  (∀ k ≤ n,
    (∀ᵐ x ∂(volume.restrict V),
      (c.st k).fields.rho x = (c'.st k).fields.rho x ∧
      (c.st k).fields.drho x = (c'.st k).fields.drho x ∧
      (c.st k).fields.h x = (c'.st k).fields.h x ∧
      ∀ i j, (c.st k).fields.dh i j x = (c'.st k).fields.dh i j x) ∧
    labelsMeeting V (c.st k).labels = labelsMeeting V (c'.st k).labels ∧
    pendingMeeting V (c.st k).pending = pendingMeeting V (c'.st k).pending ∧
    (∀ y : Fin d → ℤ, latticePoint y ∈ V → (c.good k y ↔ c'.good k y))) ∧
  (∀ᵐ x ∂(volume.restrict V), c.ω.a x = c'.ω.a x) ∧
  ∀ m ≤ c.p.S.m n, ∀ᵐ x ∂(volume.restrict V), c.ω.b m x = c'.ω.b m x

/-- `AgreeOn` implies `AgreeBelow`. -/
theorem RepairCtx.AgreeOn.agreeBelow {c c' : RepairCtx d} {V : Set (PDE.Vec d)} {n : ℕ}
    (h : c.AgreeOn c' V n) : c.AgreeBelow c' V n := by
  refine ⟨h.1, h.2.2.1, fun m hm => h.2.2.2 m (hm.trans ?_)⟩
  exact UpdateRecords.exponent_mono c.p.S (Nat.le_succ n)

/-- The data read by the mask of step `n` agree within sup distance `R` of `W`, and both histories
satisfy (H2) and the pending clause of the earlier steps. -/
structure MaskAgree (c c' : RepairCtx d) (W : Set (PDE.Vec d)) (R : ℝ) (n : ℕ) : Prop where
  p : c'.p = c.p
  scales : RecLocScales c.p
  labels : ∀ h ≤ n, ∀ β : Label d, RecNear W R β.center →
    (β ∈ (c.st h).labels ↔ β ∈ (c'.st h).labels)
  pending : ∀ h ≤ n, ∀ e : PendingEntry d,
    (∃ x ∈ eBall e.baseCenter e.baseRadius, RecNear W R x) →
      (e ∈ (c.st h).pending ↔ e ∈ (c'.st h).pending)
  good : ∀ h ≤ n, ∀ y : Fin d → ℤ, RecNear W R (latticePoint y) →
    (c.good h y ↔ c'.good h y)
  rho : ∀ h ≤ n, ∀ x, RecNear W R x → (c.st h).fields.rho x = (c'.st h).fields.rho x
  adm : ∀ h ≤ n, IsAdmissibleHierarchy c.p.S h (c.st h).labels
  adm' : ∀ h ≤ n, IsAdmissibleHierarchy c.p.S h (c'.st h).labels
  count : LabelCountFive c.p.S (c.st n).labels
  count' : LabelCountFive c.p.S (c'.st n).labels
  run : ∀ m, m + 1 ≤ n → (c.st (m + 1)).pending = c.pendingNext m
  run' : ∀ m, m + 1 ≤ n → (c'.st (m + 1)).pending = c'.pendingNext m

private theorem maskLoc_isOpen_thicken {U : Set (PDE.Vec d)} (hU : IsOpen U) (R : ℝ) :
    IsOpen (thicken R U) := by
  have h : {x : PDE.Vec d | ∃ y ∈ U, dist x y < R} = ⋃ y ∈ U, Metric.ball y R := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Metric.mem_ball, exists_prop]
  unfold thicken
  rw [h]
  exact hU.union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)

/-- Agreement of two realizations of a run on `W^{(R)}` below the update gives `MaskAgree`. -/
theorem maskAgree_of_agreeBelow {p : ConstructionParams d} (hs : RecLocScales p) {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d}
    {n : ℕ} (hRun : IsRunUpTo p kit P X run (n + 1))
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω ω' : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hω' : InRealizationSpace p.Lam ω')
    {W : Set (PDE.Vec d)} (hW : IsOpen W) {R : ℝ}
    (hag : (RepairCtx.ofRun p (good p kit run) run ω).AgreeBelow
      (RepairCtx.ofRun p (good p kit run) run ω') (thicken R W) n) :
    MaskAgree (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run ω') W R n := by
  set V := thicken R W with hV
  have hVopen : IsOpen V := maskLoc_isOpen_thicken hW _
  have hmem (x : PDE.Vec d) (hx : RecNear W R x) : x ∈ V := hx.mem_thicken le_rfl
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

end IsotropicDrift.Construction

end
