/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMaskLocal.Agree
import IsotropicDrift.Proofs.UpdateSubstepLocal.Induction

/-!
# `maskAgree_of_agreeBelow` from the run up to stage `n`

The statement of `maskAgree_of_agreeBelow` (Section 11) for a run up to `n` only: the proof
reads the steps `m + 1 ≤ n` and the representatives of the states `k ≤ n`, never step `n`.
Duplicates `maskAgree_of_agreeBelow` (which assumes `IsRunUpTo (n + 1)`) with the weaker hypothesis.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Agreement of two realizations of a run on `W^{(R)}` below the update gives `MaskAgree`. -/
theorem aclose_maskAgree_of_agreeBelow {p : ConstructionParams d} (hs : RecLocScales p) {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d}
    {n : ℕ} (hRun : IsRunUpTo p kit P X run n)
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω ω' : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hω' : InRealizationSpace p.Lam ω')
    {W : Set (PDE.Vec d)} (hW : IsOpen W) {R : ℝ}
    (hag : (RepairCtx.ofRun p (good p kit run) run ω).AgreeBelow
      (RepairCtx.ofRun p (good p kit run) run ω') (thicken R W) n) :
    MaskAgree (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run ω') W R n := by
  set V := thicken R W with hV
  have hVopen : IsOpen V := subLoc_isOpen_thicken _ hW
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
