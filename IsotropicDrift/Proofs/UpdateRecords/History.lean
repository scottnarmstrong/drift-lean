/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run

/-!
# The geometry of the earlier dates along a run (Section 11, (H2) at stage `n`)

The labels of date `h ≤ n` are the labels of `ℋ_n` of generation at most `h`, so (H2) at stage
`n` gives admissibility and the label count at every date `h ≤ n`, on every realization.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction.UpdateRecords

open IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}

/-- Outside the realization space every state of the prefix is the initial one. -/
theorem state_off (hRun : IsRunUpTo p kit P X run n) {ω : Realization d}
    (hω : ¬ InRealizationSpace p.Lam ω) {h : ℕ} (hh : h ≤ n) :
    run.state h ω = State.initial := by
  cases h with
  | zero => exact hRun.state_zero ω
  | succ k => exact (hRun.off k hh ω hω).1

/-- The labels of date `h` have generation at most `h`. -/
theorem generation_le (hRun : IsRunUpTo p kit P X run n) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) {h : ℕ} (hh : h ≤ n) :
    ∀ β ∈ (run.state h ω).labels, β.generation ≤ h := by
  induction h with
  | zero =>
    rw [hRun.state_zero ω]
    intro β hβ
    exact (notMem_empty β hβ).elim
  | succ k ih =>
    intro β hβ
    rw [(hRun.step k hh ω hω).2.1] at hβ
    rcases hβ with hβ | ⟨γ, _, α, _, rfl⟩
    · exact (ih (by omega) β hβ).trans (Nat.le_succ k)
    · exact le_rfl

/-- The labels increase with the date. -/
theorem labels_mono (hRun : IsRunUpTo p kit P X run n) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) {h : ℕ} (hh : h ≤ n) :
    (run.state h ω).labels ⊆ (run.state n ω).labels := by
  suffices ∀ k, h ≤ k → k ≤ n → (run.state h ω).labels ⊆ (run.state k ω).labels from
    this n hh le_rfl
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => Subset.rfl
  | succ k _ ih =>
    intro hkn
    rw [(hRun.step k hkn ω hω).2.1]
    exact (ih (by omega)).trans subset_union_left

/-- (H2) at stage `n` gives admissibility and the label count at every date `h ≤ n`. -/
theorem admissible_at (hRun : IsRunUpTo p kit P X run n)
    (hInd : InductionHypothesis p kit P X run n) (ω : Realization d) {h : ℕ} (hh : h ≤ n) :
    IsAdmissibleHierarchy p.S h (run.state h ω).labels ∧
      LabelCountFive p.S (run.state h ω).labels := by
  by_cases hω : InRealizationSpace p.Lam ω
  · obtain ⟨⟨⟨hpos, hfin⟩, hsep, hwin, hcount⟩, hfive⟩ := hInd.h2 ω hω
    have hsub := labels_mono hRun hω hh
    have hsubset (k : ℕ) (y : PDE.Vec d) :
        {β ∈ (run.state h ω).labels | β.generation = k ∧ β.center ∈ cube y (p.S.r k)} ⊆
          {β ∈ (run.state n ω).labels | β.generation = k ∧ β.center ∈ cube y (p.S.r k)} :=
      fun β hβ => ⟨hsub hβ.1, hβ.2⟩
    refine ⟨⟨⟨fun β hβ => ?_, fun E hE => ?_⟩, fun β hβ β' hβ' => ?_, fun β hβ => ?_,
      fun k y => ?_⟩, fun k y => ?_⟩
    · exact ⟨(hpos β (hsub hβ)).1, (hpos β (hsub hβ)).2.1, generation_le hRun hω hh β hβ⟩
    · exact (hfin E hE).subset fun β hβ => ⟨hsub hβ.1, hβ.2⟩
    · exact hsep β (hsub hβ) β' (hsub hβ')
    · exact hwin β (hsub hβ)
    · exact (encard_le_encard (hsubset k y)).trans (hcount k y)
    · exact (encard_le_encard (hsubset k y)).trans (hfive k y)
  · have hinit := state_off hRun hω hh
    have he : (run.state h ω).labels = ∅ := by rw [hinit]; rfl
    rw [he]
    refine ⟨⟨⟨by simp, fun E _ => by simp⟩, by simp, by simp, fun k y => by simp⟩,
      fun k y => by simp⟩

end IsotropicDrift.Construction.UpdateRecords
