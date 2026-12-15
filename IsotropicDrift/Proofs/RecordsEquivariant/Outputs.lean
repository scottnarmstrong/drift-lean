/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.Tests

/-!
# Admission, activity, mask and the outputs of the repair under a motion
(`p.records`(v), steps 3–4; Section 13)

If the history `cz` is the history `c` moved by `M` through stage `n`, then the active records, the
admitted groups, the mask, the new labels and the pending family of `cz` at step `n` are the moved
ones of `c`.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The history `cz` is the history `c` moved by `M` through stage `n`: same parameters, every
stage moved, labels of generation at most the stage, and the incoming residuals of equal norm. -/
structure RepairCtx.MovedThrough (M : Motion d) (ℓ : (Fin d → ℤ) → (Fin d → ℤ))
    (c cz : RepairCtx d) (n : ℕ) : Prop where
  params : cz.p = c.p
  lattice : LatticeMap M ℓ
  stage : ∀ h ≤ n, c.MovedAt M ℓ cz h
  generation : ∀ h ≤ n, ∀ β ∈ (c.st h).labels, β.generation ≤ h
  norm : ∀ h ≤ n, RepairCtx.NormMoved M c cz h

namespace RepairCtx

variable {M : Motion d} {ℓ : (Fin d → ℤ) → (Fin d → ℤ)} {c cz : RepairCtx d} {n : ℕ}

theorem MovedThrough.mono (h : c.MovedThrough M ℓ cz n) {m : ℕ} (hm : m ≤ n) :
    c.MovedThrough M ℓ cz m :=
  ⟨h.params, h.lattice, fun k hk => h.stage k (hk.trans hm),
    fun k hk => h.generation k (hk.trans hm), fun k hk => h.norm k (hk.trans hm)⟩

theorem admittedWith_move (h : c.MovedThrough M ℓ cz n) (A : Set (Record d)) :
    cz.admittedWith (M.moveRecord '' A) n = M.moveGroup '' c.admittedWith A n := by
  have hm := h.stage n le_rfl
  have h1 := T1_move (n := n) h.params h.lattice h.stage
  have h2 := T2_move (n := n) h.params hm.labels (h.norm n le_rfl)
  have h3 := T3_move (n := n) h.params hm.labels (h.generation n le_rfl) (h.norm n le_rfl)
  ext γ'
  constructor
  · rintro ⟨h9, hg, t1, t2, t3⟩
    rw [groups_move h.params hm] at hg
    obtain ⟨γ, hγ, rfl⟩ := hg
    exact ⟨γ, ⟨h9, hγ, (h1 γ).1 t1, (h2 γ).1 t2, (h3 γ).1 t3⟩, rfl⟩
  · rintro ⟨γ, ⟨h9, hγ, t1, t2, t3⟩, rfl⟩
    exact ⟨h9, by rw [groups_move h.params hm]; exact mem_image_of_mem _ hγ,
      (h1 γ).2 t1, (h2 γ).2 t2, (h3 γ).2 t3⟩

theorem staysFrom_move (A : Set (Record d)) (adm : Set (GroupBall d)) :
    staysFrom (M.moveRecord '' A) n (M.moveGroup '' adm) = M.moveRecord '' staysFrom A n adm := by
  ext q'
  obtain ⟨q, rfl⟩ := M.moveRecord_surjective q'
  simp only [staysFrom, mem_ofPred_eq, M.moveRecord_injective.mem_set_image]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [Set.forall_mem_image]
  refine forall_congr' fun γ => forall_congr' fun _ => ?_
  rw [M.groupRecords_move, M.moveRecord_injective.mem_set_image]

theorem activeAfter_move (h : c.MovedThrough M ℓ cz n) :
    ∀ m ≤ n, cz.activeAfter m = M.moveRecord '' c.activeAfter m := by
  intro m
  induction m with
  | zero => intro _; exact recordsOfDate_eq h.params h.lattice (h.stage 0 (Nat.zero_le _))
  | succ m ih =>
    intro hm
    have ih := ih (Nat.le_of_succ_le hm)
    rw [activeAfter, activeAfter, ih, admittedWith_move (h.mono (Nat.le_of_succ_le hm)),
      recordsOfDate_eq h.params h.lattice (h.stage (m + 1) hm), image_union, staysFrom_move]

theorem admitted_move (h : c.MovedThrough M ℓ cz n) :
    cz.admitted n = M.moveGroup '' c.admitted n := by
  unfold admitted
  rw [activeAfter_move h n le_rfl, admittedWith_move h]

theorem stays_move (h : c.MovedThrough M ℓ cz n) :
    cz.stays n = M.moveRecord '' c.stays n := by
  unfold stays
  rw [activeAfter_move h n le_rfl, admitted_move h, staysFrom_move]

theorem mask_move (h : c.MovedThrough M ℓ cz n) : cz.mask n = M.e '' c.mask n := by
  have hm := h.stage n le_rfl
  ext x
  obtain ⟨x, rfl⟩ := M.e.surjective x
  rw [M.e.injective.mem_set_image]
  unfold mask
  simp only [mem_ofPred_eq, activeAfter_move h n le_rfl, exists_mem_image]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨B', hB', hx⟩
    obtain ⟨B, rfl, hB⟩ := (isBase_move_iff h.params q _ B').1 hB'
    exact ⟨B, hB, by rwa [regionAt_move hm.holes, M.e.injective.mem_set_image] at hx⟩
  · rintro ⟨B, hB, hx⟩
    exact ⟨_, (isBase_move h.params q _ B).2 hB, by
      rw [regionAt_move hm.holes, M.e.injective.mem_set_image]; exact hx⟩

theorem omissions_move (h : c.MovedThrough M ℓ cz n) :
    cz.omissions n = M.movePending '' c.omissions n := by
  have hm := h.stage n le_rfl
  have hA := activeAfter_move h n le_rfl
  ext e'
  constructor
  · rintro ⟨h9, α', hα', hq, q', hv, rfl⟩
    rw [hA, candidates_move h.params hm.labels] at hα'
    obtain ⟨α, hα, rfl⟩ := hα'
    obtain ⟨q, rfl⟩ := M.moveRecord_surjective q'
    rw [hA] at hv
    rw [(qualifies_move α)] at hq
    refine ⟨_, ⟨h9, α, hα, hq, q, (vetoes_move h.params hm.holes _ q α).1 hv, rfl⟩, ?_⟩
    simp [Motion.movePending, Motion.moveCand, Motion.moveBall]
  · rintro ⟨_, ⟨h9, α, hα, hq, q, hv, rfl⟩, rfl⟩
    refine ⟨h9, M.moveCand α, ?_, (qualifies_move α).2 hq, M.moveRecord q, ?_, ?_⟩
    · rw [hA, candidates_move h.params hm.labels]; exact mem_image_of_mem _ hα
    · rw [hA]; exact (vetoes_move h.params hm.holes _ q α).2 hv
    · simp [Motion.movePending, Motion.moveCand, Motion.moveBall]

theorem continuing_move (h : c.MovedThrough M ℓ cz n) :
    cz.continuing n = M.movePending '' c.continuing n := by
  ext e'
  constructor
  · rintro ⟨q', hq', y', r, hy, rfl⟩
    rw [stays_move h] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    obtain ⟨y, rfl⟩ := M.e.surjective y'
    rw [isLeastBallOf_move h.params] at hy
    exact ⟨_, ⟨q, hq, y, r, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hq, y, r, hy, rfl⟩, rfl⟩
    exact ⟨M.moveRecord q, by rw [stays_move h]; exact mem_image_of_mem _ hq, M.e y, r,
      (isLeastBallOf_move h.params q y r).2 hy, rfl⟩

theorem pendingNext_move (h : c.MovedThrough M ℓ cz n) :
    cz.pendingNext n = M.movePending '' c.pendingNext n := by
  unfold pendingNext
  rw [continuing_move h, omissions_move h, image_union]

theorem newLabels_move (h : c.MovedThrough M ℓ cz n) :
    cz.newLabels n = mapLabel M.e '' c.newLabels n := by
  unfold newLabels
  rw [admitted_move h]
  ext β'
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, α', hα', rfl⟩
    obtain ⟨α, hα, rfl⟩ := hα'
    exact ⟨_, ⟨γ, hγ, α, hα, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨γ, hγ, α, hα, rfl⟩, rfl⟩
    exact ⟨M.moveGroup γ, mem_image_of_mem _ hγ, M.moveCand α, mem_image_of_mem _ hα, rfl⟩

end RepairCtx

end IsotropicDrift.Construction

end
