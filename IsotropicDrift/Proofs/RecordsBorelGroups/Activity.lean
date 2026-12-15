/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.Tests

/-!
# The activity of the records is measurable (Section 13)

The records active after output `m` are defined by recursion on `m`: those of date `m`, and
those active before which are not in the ancestry of a group admitted at `m`.  By induction the
membership of each listed record is an event, so the cores, candidates, groups and admitted
groups of every stage `m ≤ n` are measurable.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
variable {p : ConstructionParams d} {c : Ω → RepairCtx d} {n : ℕ}

omit [MeasurableSpace Ω] in
private theorem activeAfter_succ (h : RepairCtx d) (m : ℕ) :
    h.activeAfter (m + 1) = h.recordsOfDate (m + 1) ∪
      staysFrom (h.activeAfter m) m (h.admittedWith (h.activeAfter m) m) := by
  simp only [RepairCtx.activeAfter]

omit [MeasurableSpace Ω] in
/-- A record active after output `m` has a date at most `m`. -/
theorem rbg_activeAfter_subset (h : RepairCtx d) :
    ∀ m, ∀ q ∈ h.activeAfter m, ∃ k ≤ m, q ∈ h.recordsOfDate k := by
  intro m
  induction m with
  | zero =>
    intro q hq
    refine ⟨0, le_rfl, ?_⟩
    simpa only [RepairCtx.activeAfter] using hq
  | succ m ih =>
    intro q hq
    rw [activeAfter_succ] at hq
    rcases hq with hq | hq
    · exact ⟨m + 1, le_rfl, hq⟩
    · obtain ⟨k, hk, hq⟩ := ih q hq.1
      exact ⟨k, hk.trans (Nat.le_succ m), hq⟩

/-- An active record is listed. -/
theorem rbg_activeAfter_listed (R : RbgRecords c n) {m : ℕ} (hm : m ≤ n) (ω : Ω) :
    ∀ q ∈ (c ω).activeAfter m, ∃ j ∈ R.S ω, R.q j ω = q := by
  intro q hq
  obtain ⟨k, hk, hq⟩ := rbg_activeAfter_subset (c ω) m q hq
  rw [R.image ω k (hk.trans hm)] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  exact ⟨j, hj.1, rfl⟩

private theorem mem_recordsOfDate_iff (R : RbgRecords c n) {k j : ℕ} (hk : k ≤ n) {ω : Ω}
    (hj : j ∈ R.S ω) : R.q j ω ∈ (c ω).recordsOfDate k ↔ R.date j = k := by
  rw [R.image ω k hk]
  constructor
  · rintro ⟨i, hi, he⟩
    have : i = j := R.injOn ω hi.1 hj he
    rw [← this]
    exact hi.2
  · intro h
    exact ⟨j, ⟨hj, h⟩, rfl⟩

/-- **The activity of the listed records is measurable** (Section 13). -/
theorem rbg_measurable_activeAfter (hd : 3 ≤ d) (H : RbgData p c n) (R : RbgRecords c n) :
    ∀ m ≤ n, ∀ j, Measurable fun ω => j ∈ R.S ω ∧ R.q j ω ∈ (c ω).activeAfter m := by
  intro m
  induction m with
  | zero =>
    intro hm j
    have he : (fun ω => j ∈ R.S ω ∧ R.q j ω ∈ (c ω).activeAfter 0) =
        fun ω => j ∈ R.S ω ∧ R.date j = 0 := by
      funext ω
      refine propext (and_congr_right fun hj => ?_)
      rw [← mem_recordsOfDate_iff R hm hj]
      simp only [RepairCtx.activeAfter]
    rw [he]
    exact (R.hS j).and measurable_const
  | succ m ih =>
    intro hm j
    have hmn : m ≤ n := (Nat.le_succ m).trans hm
    have hA := ih hmn
    obtain ⟨St⟩ := rbg_exists_stage hd H R hmn hA (rbg_activeAfter_listed R hmn)
    have hd0 : 0 < d := by omega
    have he : (fun ω => j ∈ R.S ω ∧ R.q j ω ∈ (c ω).activeAfter (m + 1)) =
        fun ω => j ∈ R.S ω ∧ (R.date j = m + 1 ∨
          ((j ∈ R.S ω ∧ R.q j ω ∈ (c ω).activeAfter m) ∧ m + 1 < R.date j + 9 ∧
            ∀ g, (g ∈ St.groups.S ω ∧
                St.group g ω ∈ (c ω).admittedWith ((c ω).activeAfter m) m) →
              ¬ ∃ k, k ∈ St.coreIdx g ω ∧ 2 * j ∈ St.cores.M k ω)) := by
      funext ω
      refine propext (and_congr_right fun hj => ?_)
      rw [activeAfter_succ, mem_union, mem_recordsOfDate_iff R hm hj]
      refine or_congr_right ?_
      unfold staysFrom
      rw [mem_ofPred_eq, R.q_date ω j]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨hj, h1⟩, h2, fun g hg h => ?_⟩
        exact h3 _ hg.2 ((St.mem_groupRecords_iff hg.1 hj).2 h)
      · rintro ⟨⟨-, h1⟩, h2, h3⟩
        refine ⟨h1, h2, fun γ hγ hq => ?_⟩
        have hγ' : γ ∈ (c ω).groups ((c ω).activeAfter m) m := hγ.2.1
        rw [← St.groups_image ω] at hγ'
        obtain ⟨g, hg, rfl⟩ := hγ'
        exact h3 g ⟨hg, hγ⟩ ((St.mem_groupRecords_iff hg hj).1 hq)
    rw [he]
    refine (R.hS j).and (measurable_const.or ((hA j).and (measurable_const.and
      (Measurable.forall fun g => (St.measurable_admitted hd0 H hmn g).imp ?_))))
    exact (Measurable.exists fun k => (St.measurable_coreIdx g k).and
      (St.cores.hM k (2 * j))).not

end IsotropicDrift.Proofs.RecordsBorelGroups

end
