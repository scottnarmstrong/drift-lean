/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.Merge.Reach

/-! # Survival of recent records in the next pending family -/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem mergeRoundsFn_ancestry_preserved {ι : Type*} {F : Set (MBall d ι)} {D : ℝ} {W : ℕ}
    (j : ℕ) {B : MBall d ι} (hB : B ∈ mergeRoundsFn D W F j) {x : ι} (hx : x ∈ B.ancestry) :
    ∃ C ∈ F, x ∈ C.ancestry := by
  induction j generalizing B with
  | zero => exact ⟨B, hB, hx⟩
  | succ j ih =>
    obtain ⟨C, hC, _, ⟨_, rfl⟩ | ⟨_, hCmerge⟩⟩ := hB
    · exact ih hC hx
    · rw [hCmerge.2.2] at hx
      obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.mp hx
      exact ih (joinComponent_subset hC hA) hxA

/-- Every ancestor of a merge output is an ancestor of an input. -/
theorem ancestor_input_of_mergeOutput {ι : Type*} {F : Set (MBall d ι)} {D : ℝ} {W : ℕ}
    {B : MBall d ι} (hB : B ∈ mergeOutput D W F) {x : ι} (hx : x ∈ B.ancestry) :
    ∃ C ∈ F, x ∈ C.ancestry :=
  mergeRoundsFn_ancestry_preserved _ hB hx

private theorem record_core_date (c : RepairCtx d) {A : Set (Record d)} {n j : ℕ}
    {B : CoreBall d} (hB : B ∈ c.coresAfter A n j) {q : Record d} (hq : Sum.inl q ∈ B.ancestry) :
    q.date + 5 ≤ n + 1 := by
  induction j generalizing B with
  | zero =>
    obtain ⟨C, hC, hqC⟩ := ancestor_input_of_mergeOutput hB hq
    obtain ⟨q', _, _, hdate, y, r, _, rfl⟩ := hC
    have he : q = q' := Sum.inl.inj (mem_singleton_iff.mp hqC)
    exact he ▸ hdate
  | succ j ih =>
    have hB' : B ∈ mergeOutput 6 (c.p.capW1 n)
        ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' c.coresAfter A n j ∪
          {b | ∃ β ∈ (c.st n).labels, β.generation = max 9 (n - 3) + j ∧
            b = RepairCtx.labelBall β}) := hB.1
    obtain ⟨C, hC, hqC⟩ := ancestor_input_of_mergeOutput hB' hq
    rcases hC with ⟨C', hC', rfl⟩ | ⟨β, _, _, rfl⟩
    · exact ih hC' hqC
    · exact False.elim (Sum.inl_ne_inr (mem_singleton_iff.mp hqC))

/-- The upper date bound on the ancestry of an admitted group used at Section 12. -/
theorem record_date_le_of_mem_admitted_group (c : RepairCtx d) {n : ℕ} {γ : GroupBall d}
    (hγ : γ ∈ c.admitted n) {q : Record d} (hq : q ∈ groupRecords γ) :
    q.date + 5 ≤ n + 1 := by
  obtain ⟨B, hB, hqB⟩ := hq
  obtain ⟨α, hαγ, hBα⟩ := mem_iUnion₂.mp hB
  have hγ' : γ ∈ mergeOutput 4 (c.p.capW0 n) (c.groupInputs (c.activeAfter n) n) :=
    hγ.2.1
  obtain ⟨Γ, hΓ, hαΓ⟩ := ancestor_input_of_mergeOutput hγ' hαγ
  obtain ⟨_, α', hα', _, _, rfl⟩ := hΓ
  have he : α = α' := mem_singleton_iff.mp hαΓ
  subst α'
  have hα : α ∈ mergeOutput c.p.K.rSep (c.p.capW0 n) (c.candInputs (c.activeAfter n) n) := hα'
  obtain ⟨C, hC, hBC⟩ := ancestor_input_of_mergeOutput hα hBα
  obtain ⟨B', hB', rfl⟩ := hC
  have he : B = B' := mem_singleton_iff.mp hBC
  subst B'
  exact record_core_date c hB' hqB

/-- An active record of age at most one before the step still has a continuing entry at the
next output, for every least enclosing ball of its cluster (Section 12). -/
theorem mem_continuing_of_recent_record (c : RepairCtx d) {n : ℕ} {q : Record d}
    (hactive : q ∈ c.activeAfter n) (hdate : n ≤ q.date + 1) {y : PDE.Vec d} {r : ℝ}
    (hball : c.IsLeastBallOf q y r) :
    (⟨PendingKind.cont, q, y, (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r⟩ :
      PendingEntry d) ∈ c.continuing n := by
  refine ⟨q, ⟨hactive, by omega, ?_⟩, y, r, hball, rfl⟩
  intro γ hγ hq
  have h := record_date_le_of_mem_admitted_group c hγ hq
  omega

end IsotropicDrift.Construction

end
