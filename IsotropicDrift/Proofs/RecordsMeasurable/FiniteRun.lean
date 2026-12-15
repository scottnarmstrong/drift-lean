/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
import IsotropicDrift.Proofs.RecordsMeasurable.FinitePending
import IsotropicDrift.Proofs.RecordsMeasurable.FiniteLabels
import IsotropicDrift.Proofs.RecordsBuild.PendingMain
import IsotropicDrift.Proofs.RecordsLocal.LocalScales
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Probability.GoodEvent

/-!
# Finiteness of the labels and pending entries meeting a bounded set (`p.records`(v), Section 13)

On a run with the induction prefix, only finitely many labels and pending entries of each state
`k ≤ n` meet a bounded set: labels by (H2), pending entries by the owner estimate of
`p.records`(i) (`records_pending`) and the local finiteness of the merges.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The candidates of the stage-`m` admission form a locally finite merge input. -/
private theorem recMeas_candidates_input (c : RepairCtx d) (hs : RecLocScales c.p) {m : ℕ}
    (hm : 8 ≤ m) (hH : IsAdmissibleHierarchy c.p.S m (c.st m).labels)
    (hcount : LabelCountFive c.p.S (c.st m).labels) :
    ∃ u, IsMergeInput u (c.candidates (c.activeAfter m) m) := by
  have hin := (hs.inputs c rfl m hm hH hcount).2.2.1
  have hD : 1 ≤ c.p.K.rSep := by
    have h1 := c.p.K.rSep_ge
    have h2 : (1 : ℝ) ≤ cRad d := by
      unfold cRad
      have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
      linarith only [hp]
    linarith only [h1, h2]
  obtain ⟨u, hu⟩ : ∃ u, ∀ j, IsMergeInput u
      (mergeRoundsFn c.p.K.rSep (c.p.capW0 m) (c.candInputs (c.activeAfter m) m) j) :=
    ⟨_, fun j => (mergeRoundsFn_input (W := c.p.capW0 m) hD hin j).1⟩
  exact ⟨u, hu _⟩

/-- **Finiteness of the labels and pending entries meeting a bounded set.** -/
theorem records_meeting_finite (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ V : Set (PDE.Vec d), Bornology.IsBounded V → ∀ k ≤ n, ∀ ω : Realization d,
        InRealizationSpace p.Lam ω →
        (labelsMeeting V (run.state k ω).labels).Finite ∧
          (pendingMeeting V (run.state k ω).pending).Finite := by
  refine ((forConstructionsK_of_recLocScales hd (Ψ := fun p _ _ _ _ _ => RecLocScales p)
    fun _ hs _ _ _ _ _ => hs).and (records_pending hd)).mono ?_
  intro p kit Ω _ P X ⟨hs, hpend⟩ run n hrun hI V hV k hk ω hω
  refine ⟨labelsMeeting_finite p.S ((hI k hk).h2 ω hω).1 hV, ?_⟩
  cases k with
  | zero =>
    rw [hrun.state_zero ω]
    have : pendingMeeting V (State.initial (d := d)).pending = ∅ := by
      ext e
      simp only [pendingMeeting, State.initial, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨he, _⟩
      exact he
    rw [this]
    exact finite_empty
  | succ m =>
    have hmn : m < n := Nat.lt_of_succ_le hk
    have hr : ∀ h, 0 < p.S.r h := fun h => hierarchy_radius_pos p.S h
    have hpe : (run.state (m + 1) ω).pending = (RepairCtx.ofRun p (good p kit run) run ω).pendingNext m :=
      (hrun.step m (Nat.lt_succ_of_lt hmn) ω hω).2.2.1
    rw [hpe]
    have hrm : IsRunUpTo p kit P X run (m + 1) := hrun.restrict (by omega)
    obtain ⟨-, hclu⟩ := hpend run m hrm (fun i hi => hI i (by omega)) ω hω _ rfl
    rw [hpe] at hclu
    have hclu' : ∀ e ∈ (RepairCtx.ofRun p (good p kit run) run ω).pendingNext m,
        ∀ x ∈ eBall e.baseCenter e.baseRadius,
        ∃ y ∈ (RepairCtx.ofRun p (good p kit run) run ω).cluster e.owner,
          PDE.vecEuclideanNorm (x - y) < p.S.r (m + 1) + 1 :=
      fun e he x hx => hclu e he x (Or.inl hx) 1 one_pos
    by_cases hm8 : 8 ≤ m
    · obtain ⟨u, hu⟩ := recMeas_candidates_input (RepairCtx.ofRun p (good p kit run) run ω) hs hm8
        ((hI m (by omega)).h2 ω hω).1 ((hI m (by omega)).h2 ω hω).2
      exact pendingMeeting_finite_of_near (RepairCtx.ofRun p (good p kit run) run ω)
        (by omega) hr m hclu' (fun _ => hu) hV
    · exact pendingMeeting_finite_of_near (RepairCtx.ofRun p (good p kit run) run ω)
        (by omega) hr m (u := 0) hclu' (fun h => absurd h (by omega)) hV

end IsotropicDrift.Construction

end
