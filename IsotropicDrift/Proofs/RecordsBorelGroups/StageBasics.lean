/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.Stage

/-!
# The members and cores of a listed group (Section 13)
-/

@[expose] public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

namespace RbgStage

variable {c : Ω → RepairCtx d} {n m : ℕ} {R : RbgRecords c n} {A : Ω → Set (Record d)}
  (St : RbgStage R m A)

/-- The base listing of the cores. -/
def coreBase : ℕ → Ω → Record d ⊕ Label d := rbgBase R.q St.lab

/-- The `k`-th core. -/
def core (k : ℕ) (ω : Ω) : CoreBall d := St.cores.ball St.coreBase k ω

/-- The `a`-th candidate. -/
def cand (a : ℕ) (ω : Ω) : CandBall d := St.cands.ball St.core a ω

/-- The `g`-th group. -/
def group (g : ℕ) (ω : Ω) : GroupBall d := St.groups.ball St.cand g ω

/-- The indices of the cores of the `g`-th group. -/
def coreIdx (g : ℕ) (ω : Ω) : Set ℕ := {k | ∃ a ∈ St.groups.M g ω, k ∈ St.cands.M a ω}

theorem measurable_coreIdx (g k : ℕ) : Measurable fun ω => k ∈ St.coreIdx g ω :=
  Measurable.exists fun a => (St.groups.hM g a).and (St.cands.hM a k)

theorem cores_image (ω : Ω) : (fun k => St.core k ω) '' St.cores.S ω = (c ω).cores (A ω) m :=
  St.cores_family ω

theorem cands_image (ω : Ω) :
    (fun a => St.cand a ω) '' St.cands.S ω = (c ω).candidates (A ω) m :=
  St.cands_family ω

theorem groups_image (ω : Ω) :
    (fun g => St.group g ω) '' St.groups.S ω = (c ω).groups (A ω) m :=
  St.groups_family ω

theorem core_injOn (ω : Ω) : InjOn (fun k => St.core k ω) (St.cores.S ω) :=
  St.cores_injOn ω

theorem cand_injOn (ω : Ω) : InjOn (fun a => St.cand a ω) (St.cands.S ω) :=
  St.cands_injOn ω

theorem group_injOn (ω : Ω) : InjOn (fun g => St.group g ω) (St.groups.S ω) :=
  St.groups_injOn ω

theorem groupCores_eq (g : ℕ) (ω : Ω) :
    groupCores (St.group g ω) = (fun k => St.core k ω) '' St.coreIdx g ω := by
  ext co
  simp only [groupCores, mem_iUnion, exists_prop, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, k, hk, rfl⟩
    exact ⟨k, ⟨a, ha, hk⟩, rfl⟩
  · rintro ⟨k, ⟨a, ha, hk⟩, rfl⟩
    exact ⟨St.cand a ω, ⟨a, ha, rfl⟩, k, hk, rfl⟩

theorem members_subset {g : ℕ} {ω : Ω} (hg : g ∈ St.groups.S ω) :
    St.groups.M g ω ⊆ St.cands.S ω :=
  (St.groups_good ω g hg).1

theorem members_finite {g : ℕ} {ω : Ω} (hg : g ∈ St.groups.S ω) :
    (St.groups.M g ω).Finite :=
  (St.groups_good ω g hg).2.1

theorem coreIdx_subset {g : ℕ} {ω : Ω} (hg : g ∈ St.groups.S ω) :
    St.coreIdx g ω ⊆ St.cores.S ω := by
  rintro k ⟨a, ha, hk⟩
  exact (St.cands_good ω a (St.members_subset hg ha)).1 hk

theorem coreIdx_finite {g : ℕ} {ω : Ω} (hg : g ∈ St.groups.S ω) :
    (St.coreIdx g ω).Finite := by
  have he : St.coreIdx g ω = ⋃ a ∈ St.groups.M g ω, St.cands.M a ω := by
    ext k
    simp only [coreIdx, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [he]
  exact (St.members_finite hg).biUnion fun a ha =>
    (St.cands_good ω a (St.members_subset hg ha)).2.1

theorem core_radius_pos {k : ℕ} {ω : Ω} (hk : k ∈ St.cores.S ω) : 0 < St.cores.r k ω :=
  (St.cores_good ω k hk).2.2.2.1

/-- The number of cores of a listed group is the number of its core indices. -/
theorem ncard_groupCores {g : ℕ} {ω : Ω} (hg : g ∈ St.groups.S ω) :
    (groupCores (St.group g ω)).ncard = (St.coreIdx g ω).ncard := by
  rw [St.groupCores_eq]
  exact ((St.core_injOn ω).mono (St.coreIdx_subset hg)).ncard_image

/-- A listed record lies in the ancestry of a listed group iff its index is an ancestor of one
of the cores of the group. -/
theorem mem_groupRecords_iff {g j : ℕ} {ω : Ω} (hg : g ∈ St.groups.S ω) (hj : j ∈ R.S ω) :
    R.q j ω ∈ groupRecords (St.group g ω) ↔
      ∃ k, k ∈ St.coreIdx g ω ∧ 2 * j ∈ St.cores.M k ω := by
  change (∃ co ∈ groupCores (St.group g ω), Sum.inl (R.q j ω) ∈ co.ancestry) ↔ _
  rw [St.groupCores_eq]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, i, hi, he⟩
    obtain ⟨h2, he⟩ := rbgBase_eq_inl_iff.1 he
    have hiT := (St.cores_good ω k (St.coreIdx_subset hg hk)).1 hi
    have hiS : i / 2 ∈ R.S ω := hiT.elim (fun h => h.2) fun h => absurd h2 h.1
    have hij : i / 2 = j := R.injOn ω hiS hj he
    have : i = 2 * j := by omega
    exact ⟨k, hk, this ▸ hi⟩
  · rintro ⟨k, hk, hi⟩
    exact ⟨_, ⟨k, hk, rfl⟩, 2 * j, hi, rbgBase_even _ _ _ _⟩

end RbgStage

end IsotropicDrift.Proofs.RecordsBorelGroups

end
