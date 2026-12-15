/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.StageBasics
public import IsotropicDrift.Proofs.RecordsBorelGroups.Cutoffs
import IsotropicDrift.Proofs.RecordsBorelGroups.Activity

/-!
# The admitted repair groups and the contact events are measurable (Section 13, Section 14)

The listing of the repair groups of step `n` with their members, cores, centres and radii, and
the measurability of the contact event, of the number of contact cores and of the core hit event
of an open set.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
variable {p : ConstructionParams d} {c : Ω → RepairCtx d} {n : ℕ}

/-- **The repair groups of the stage `m ≤ n` are listed**: records, active records, cores,
candidates and groups, with measurable admission. -/
theorem rbg_exists_repair_groups (hd : 3 ≤ d) (H : RbgData p c n) {m : ℕ} (hm : m ≤ n) :
    ∃ (R : RbgRecords c n) (St : RbgStage R m fun ω => (c ω).activeAfter m),
      (∀ j, Measurable fun ω => j ∈ R.S ω ∧ R.q j ω ∈ (c ω).activeAfter m) ∧
      (∀ g, Measurable fun ω => g ∈ St.groups.S ω ∧ St.group g ω ∈ (c ω).admitted m) ∧
      (∀ ω, (c ω).admitted m = (fun g => St.group g ω) ''
        {g | g ∈ St.groups.S ω ∧ St.group g ω ∈ (c ω).admitted m}) ∧
      ∀ ω, InjOn (fun g => St.group g ω)
        {g | g ∈ St.groups.S ω ∧ St.group g ω ∈ (c ω).admitted m} := by
  have hd0 : 0 < d := by omega
  obtain ⟨R⟩ := rbg_exists_records hd H
  have hA := rbg_measurable_activeAfter hd H R m hm
  obtain ⟨St⟩ := rbg_exists_stage hd H R hm hA (rbg_activeAfter_listed R hm)
  refine ⟨R, St, hA, fun g => St.measurable_admitted hd0 H hm g, fun ω => ?_,
    fun ω => (St.group_injOn ω).mono fun g hg => hg.1⟩
  refine Subset.antisymm (fun γ hγ => ?_) ?_
  · have hγ' : γ ∈ (c ω).groups ((c ω).activeAfter m) m := hγ.2.1
    rw [← St.groups_image ω] at hγ'
    obtain ⟨g, hg, rfl⟩ := hγ'
    exact ⟨g, ⟨hg, hγ⟩, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact hg.2

/-- **The contact event, the number of contact cores and the core hit event of an open set are
measurable** (Section 14). -/
theorem rbg_measurable_contact (hd : 3 ≤ d) (H : RbgData p c n) {Q : Set (PDE.Vec d)}
    (hQ : IsOpen Q) :
    (Measurable fun ω => {γ | γ ∈ (c ω).admitted n ∧
        (closure Q ∩ repairBall γ).Nonempty}.Nonempty) ∧
    (Measurable fun ω => ∑ᶠ γ ∈ {γ | γ ∈ (c ω).admitted n ∧
        (closure Q ∩ repairBall γ).Nonempty}, (groupCores γ).ncard) ∧
    Measurable fun ω => 9 ≤ n + 1 ∧ ∃ γ ∈ (c ω).admitted n, ∃ co ∈ groupCores γ,
      (closure Q ∩ eBall co.center (3.65 * co.radius)).Nonempty := by
  obtain ⟨R, St, -, hadm, himg, hinj⟩ := rbg_exists_repair_groups hd H le_rfl
  have hQm : RbgOpen fun _ : Ω => Q := ⟨fun _ => hQ, fun _ => measurable_const⟩
  have hcl : ∀ U : Set (PDE.Vec d), IsOpen U →
      ((closure Q ∩ U).Nonempty ↔ (Q ∩ U).Nonempty) := fun U hU =>
    closure_inter_open_nonempty_iff hU
  let J : Ω → Set ℕ := fun ω => {g | (g ∈ St.groups.S ω ∧
    St.group g ω ∈ (c ω).admitted n) ∧
      (Q ∩ eBall (St.groups.c g ω) (2 * St.groups.r g ω)).Nonempty}
  have hJ : ∀ g, Measurable fun ω => g ∈ J ω := fun g =>
    (hadm g).and (rbg_measurable_inter_nonempty hQm
      (rbgOpen_eBall (St.groups.hc g) ((St.groups.hr g).const_mul 2)))
  have hG : ∀ ω, {γ | γ ∈ (c ω).admitted n ∧ (closure Q ∩ repairBall γ).Nonempty} =
      (fun g => St.group g ω) '' J ω := by
    intro ω
    ext γ
    constructor
    · rintro ⟨hγ, hne⟩
      rw [himg ω] at hγ
      obtain ⟨g, hg, rfl⟩ := hγ
      exact ⟨g, ⟨hg, (hcl _ (rbg_isOpen_eBall _ _)).1 hne⟩, rfl⟩
    · rintro ⟨g, ⟨hg, hne⟩, rfl⟩
      exact ⟨hg.2, (hcl _ (rbg_isOpen_eBall _ _)).2 hne⟩
  have hJinj : ∀ ω, InjOn (fun g => St.group g ω) (J ω) := fun ω =>
    (hinj ω).mono fun g hg => hg.1
  refine ⟨?_, ?_, ?_⟩
  · have he : (fun ω => {γ | γ ∈ (c ω).admitted n ∧
        (closure Q ∩ repairBall γ).Nonempty}.Nonempty) = fun ω => ∃ g, g ∈ J ω := by
      funext ω
      rw [hG ω, image_nonempty]
      rfl
    rw [he]
    exact Measurable.exists hJ
  · have he : (fun ω => ∑ᶠ γ ∈ {γ | γ ∈ (c ω).admitted n ∧
        (closure Q ∩ repairBall γ).Nonempty}, (groupCores γ).ncard) =
        fun ω => ∑ᶠ g ∈ J ω, (St.coreIdx g ω).ncard := by
      funext ω
      rw [hG ω, finsum_mem_image (hJinj ω)]
      exact finsum_mem_congr rfl fun g hg => St.ncard_groupCores hg.1.1
    rw [he]
    exact rbg_measurable_finsum_nat hJ fun g =>
      rbg_measurable_ncard (St.measurable_coreIdx g)
  · have he : (fun ω => 9 ≤ n + 1 ∧ ∃ γ ∈ (c ω).admitted n, ∃ co ∈ groupCores γ,
          (closure Q ∩ eBall co.center (3.65 * co.radius)).Nonempty) =
        fun ω => 9 ≤ n + 1 ∧ ∃ g, (g ∈ St.groups.S ω ∧
          St.group g ω ∈ (c ω).admitted n) ∧ ∃ k, k ∈ St.coreIdx g ω ∧
            (Q ∩ eBall (St.cores.c k ω) (3.65 * St.cores.r k ω)).Nonempty := by
      funext ω
      refine propext (and_congr_right fun _ => ⟨?_, ?_⟩)
      · rintro ⟨γ, hγ, co, hco, hne⟩
        rw [himg ω] at hγ
        obtain ⟨g, hg, rfl⟩ := hγ
        rw [St.groupCores_eq] at hco
        obtain ⟨k, hk, rfl⟩ := hco
        exact ⟨g, hg, k, hk, (hcl _ (rbg_isOpen_eBall _ _)).1 hne⟩
      · rintro ⟨g, hg, k, hk, hne⟩
        refine ⟨_, hg.2, St.core k ω, ?_, (hcl _ (rbg_isOpen_eBall _ _)).2 hne⟩
        rw [St.groupCores_eq]
        exact ⟨k, hk, rfl⟩
    rw [he]
    exact measurable_const.and (Measurable.exists fun g => (hadm g).and
      (Measurable.exists fun k => (St.measurable_coreIdx g k).and
        (rbg_measurable_inter_nonempty hQm
          (rbgOpen_eBall (St.cores.hc k) ((St.cores.hr k).const_mul 3.65)))))

end IsotropicDrift.Proofs.RecordsBorelGroups

end
