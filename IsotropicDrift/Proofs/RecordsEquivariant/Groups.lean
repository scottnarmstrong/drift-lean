/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.Cores

/-!
# The merges of `d.admission` under a motion (`p.records`(v), steps 2–4; Section 13)

If `cz` is `c` moved by `M` through stage `n`, the cores, candidates and groups produced from the
moved family of active records are the moved ones.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace RepairCtx

variable {M : Motion d} {ℓ : (Fin d → ℤ) → (Fin d → ℤ)} {c cz : RepairCtx d} {n : ℕ}

theorem labelBall_move (β : Label d) :
    labelBall (mapLabel M.e β) = M.moveCore (labelBall β) := by
  simp [labelBall, Motion.moveCore, Motion.moveBall, mapLabel, Motion.moveAnc]

theorem coreInputs_move (hp : cz.p = c.p) (A : Set (Record d)) (n : ℕ) :
    cz.coreInputs (M.moveRecord '' A) n = M.moveCore '' c.coreInputs A n := by
  ext b
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h1, h2, y, r, hy, rfl⟩
    obtain ⟨y, rfl⟩ := M.e.surjective y
    rw [isLeastBallOf_move hp] at hy
    refine ⟨⟨y, 2.3 * r, 1, {Sum.inl q}⟩, ⟨q, hq, h1, h2, y, r, hy, rfl⟩, ?_⟩
    simp [Motion.moveCore, Motion.moveBall, Motion.moveAnc]
  · rintro ⟨_, ⟨q, hq, h1, h2, y, r, hy, rfl⟩, rfl⟩
    refine ⟨M.moveRecord q, ⟨q, hq, rfl⟩, h1, h2, M.e y, r, ?_, ?_⟩
    · exact (isLeastBallOf_move hp q y r).2 hy
    · simp [Motion.moveCore, Motion.moveBall, Motion.moveAnc]

theorem reset_move (b : CoreBall d) :
    ({ M.moveCore b with weight := 1 } : CoreBall d) =
      M.moveCore ({ b with weight := 1 } : CoreBall d) := rfl

theorem absorb_move (hp : cz.p = c.p) (hlab : (cz.st n).labels = mapLabel M.e '' (c.st n).labels)
    (k : ℕ) (cur : Set (CoreBall d)) :
    cz.absorb n k (M.moveCore '' cur) = M.moveCore '' c.absorb n k cur := by
  have hinput : ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' (M.moveCore '' cur) ∪
      {b | ∃ β ∈ (cz.st n).labels, β.generation = k ∧ b = labelBall β}) =
      M.moveCore '' ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' cur ∪
        {b | ∃ β ∈ (c.st n).labels, β.generation = k ∧ b = labelBall β}) := by
    rw [image_union, image_image, image_image]
    refine congrArg₂ _ ?_ ?_
    · exact image_congr fun b _ => reset_move b
    · ext b
      constructor
      · rintro ⟨β, hβ, hk, rfl⟩
        rw [hlab] at hβ
        obtain ⟨β, hβ, rfl⟩ := hβ
        exact ⟨labelBall β, ⟨β, hβ, hk, rfl⟩, (labelBall_move β).symm⟩
      · rintro ⟨_, ⟨β, hβ, hk, rfl⟩, rfl⟩
        exact ⟨mapLabel M.e β, by rw [hlab]; exact mem_image_of_mem _ hβ, hk, (labelBall_move β).symm⟩
  unfold absorb
  rw [hinput, hp]
  generalize ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' cur ∪
        {b | ∃ β ∈ (c.st n).labels, β.generation = k ∧ b = labelBall β}) = X
  have hm : mergeOutput 6 (c.p.capW1 n) (M.moveCore '' X) =
      M.moveCore '' mergeOutput 6 (c.p.capW1 n) X :=
    Motion.mergeOutput_move M.moveAnc_injective _ _ _
  rw [hm]
  ext b
  constructor
  · rintro ⟨⟨b0, hb0, rfl⟩, hq⟩
    exact ⟨b0, ⟨hb0, (M.exists_inl_mem_moveAnc_image _).1 hq⟩, rfl⟩
  · rintro ⟨b0, ⟨hb0, hq⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hb0, (M.exists_inl_mem_moveAnc_image _).2 hq⟩

theorem coresAfter_move (hp : cz.p = c.p)
    (hlab : (cz.st n).labels = mapLabel M.e '' (c.st n).labels) (A : Set (Record d)) (i : ℕ) :
    cz.coresAfter (M.moveRecord '' A) n i = M.moveCore '' c.coresAfter A n i := by
  induction i with
  | zero =>
    rw [coresAfter, coresAfter, coreInputs_move hp, hp]
    exact Motion.mergeOutput_move M.moveAnc_injective _ _ _
  | succ i ih =>
    rw [coresAfter, coresAfter, ih]
    exact absorb_move hp hlab _ _

theorem cores_move (hp : cz.p = c.p) (hlab : (cz.st n).labels = mapLabel M.e '' (c.st n).labels)
    (A : Set (Record d)) :
    cz.cores (M.moveRecord '' A) n = M.moveCore '' c.cores A n :=
  coresAfter_move hp hlab A _

theorem candInputs_move (hp : cz.p = c.p) (hlab : (cz.st n).labels = mapLabel M.e '' (c.st n).labels)
    (A : Set (Record d)) :
    cz.candInputs (M.moveRecord '' A) n = M.moveCand '' c.candInputs A n := by
  unfold candInputs
  rw [cores_move hp hlab, hp]
  ext b
  constructor
  · rintro ⟨_, ⟨co, hco, rfl⟩, rfl⟩
    exact ⟨_, ⟨co, hco, rfl⟩, by simp [Motion.moveCand, Motion.moveBall, Motion.moveCore]⟩
  · rintro ⟨_, ⟨co, hco, rfl⟩, rfl⟩
    exact ⟨_, ⟨co, hco, rfl⟩, by simp [Motion.moveCand, Motion.moveBall, Motion.moveCore]⟩

theorem candidates_move (hp : cz.p = c.p) (hlab : (cz.st n).labels = mapLabel M.e '' (c.st n).labels)
    (A : Set (Record d)) :
    cz.candidates (M.moveRecord '' A) n = M.moveCand '' c.candidates A n := by
  unfold candidates
  rw [candInputs_move hp hlab, hp]
  exact Motion.mergeOutput_move M.moveCore_injective _ _ _

theorem isBase_move_iff (hp : cz.p = c.p) (q : Record d) (t : ℕ) (B' : Set (PDE.Vec d)) :
    cz.IsBase (M.moveRecord q) t B' ↔ ∃ B, B' = M.e '' B ∧ c.IsBase q t B := by
  constructor
  · rintro ⟨y, r, hy, rfl⟩
    obtain ⟨y, rfl⟩ := M.e.surjective y
    rw [isLeastBallOf_move hp] at hy
    exact ⟨recordBase q t y r, (image_recordBase (M := M) q t y r).symm, y, r, hy, rfl⟩
  · rintro ⟨B, rfl, h⟩
    exact (isBase_move hp q t B).2 h

theorem regionAt_move (hm : cz.holes n = M.moveHole '' c.holes n) (B : Set (PDE.Vec d)) :
    cz.regionAt n (M.e '' B) = M.e '' c.regionAt n B := by
  unfold regionAt
  rw [hm, M.image_region]

theorem vetoes_move (hp : cz.p = c.p) (hm : cz.holes n = M.moveHole '' c.holes n)
    (A : Set (Record d)) (q : Record d) (α : CandBall d) :
    cz.Vetoes (M.moveRecord '' A) n (M.moveRecord q) (M.moveCand α) ↔ c.Vetoes A n q α := by
  unfold Vetoes
  rw [M.moveRecord_injective.mem_set_image]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  simp only [isBase_move_iff hp]
  constructor
  · rintro ⟨_, ⟨B, rfl, hB⟩, hne⟩
    refine ⟨B, hB, ?_⟩
    have hball : (M.moveCand α).center = M.e α.center := rfl
    have hrad : (M.moveCand α).radius = α.radius := rfl
    rw [hball, hrad, regionAt_move hm, ← M.image_eBall, regionAt_move hm,
      ← image_inter M.e.injective] at hne
    exact image_nonempty.1 hne
  · rintro ⟨B, hB, hne⟩
    refine ⟨_, ⟨B, rfl, hB⟩, ?_⟩
    have hball : (M.moveCand α).center = M.e α.center := rfl
    have hrad : (M.moveCand α).radius = α.radius := rfl
    rw [hball, hrad, regionAt_move hm, ← M.image_eBall, regionAt_move hm,
      ← image_inter M.e.injective]
    exact hne.image _

theorem qualifies_move (α : CandBall d) :
    Qualifies n (M.moveCand α) ↔ Qualifies n α := by
  unfold Qualifies
  constructor
  · rintro ⟨_, ⟨co, hco, rfl⟩, q, hq, hd⟩
    refine ⟨co, hco, ?_⟩
    obtain ⟨q', rfl⟩ := M.moveRecord_surjective q
    obtain ⟨x, hx, hxq⟩ := hq
    cases x with
    | inl a =>
      obtain rfl := M.moveRecord_injective (Sum.inl_injective hxq)
      exact ⟨a, hx, hd⟩
    | inr b => simp [Motion.moveAnc] at hxq
  · rintro ⟨co, hco, q, hq, hd⟩
    exact ⟨_, ⟨co, hco, rfl⟩, M.moveRecord q, ⟨Sum.inl q, hq, rfl⟩, hd⟩

theorem groupInputs_move (hp : cz.p = c.p) (hm : c.MovedAt M ℓ cz n)
    (A : Set (Record d)) :
    cz.groupInputs (M.moveRecord '' A) n = M.moveGroup '' c.groupInputs A n := by
  have hlab := hm.labels
  have hholes := hm.holes
  unfold groupInputs
  rw [candidates_move hp hlab, hp]
  have hveto (α : CandBall d) : (¬ ∃ q', cz.Vetoes (M.moveRecord '' A) n q' (M.moveCand α)) ↔
      ¬ ∃ q, c.Vetoes A n q α := by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨q', hq'⟩
      obtain ⟨q, rfl⟩ := M.moveRecord_surjective q'
      exact ⟨q, (vetoes_move hp hholes A q α).1 hq'⟩
    · rintro ⟨q, hq⟩
      exact ⟨M.moveRecord q, (vetoes_move hp hholes A q α).2 hq⟩
  ext b
  constructor
  · rintro ⟨h9, _, ⟨α, hα, rfl⟩, hq, hv, rfl⟩
    refine ⟨_, ⟨h9, α, hα, (qualifies_move α).1 hq, (hveto α).1 hv, rfl⟩, ?_⟩
    simp [Motion.moveGroup, Motion.moveBall, Motion.moveCand]
    exact (Set.ncard_image_of_injective _ M.moveCore_injective).symm
  · rintro ⟨_, ⟨h9, α, hα, hq, hv, rfl⟩, rfl⟩
    refine ⟨h9, M.moveCand α, mem_image_of_mem _ hα, (qualifies_move α).2 hq, (hveto α).2 hv, ?_⟩
    simp [Motion.moveGroup, Motion.moveBall, Motion.moveCand]
    exact (Set.ncard_image_of_injective _ M.moveCore_injective).symm

theorem groups_move (hp : cz.p = c.p) (hm : c.MovedAt M ℓ cz n) (A : Set (Record d)) :
    cz.groups (M.moveRecord '' A) n = M.moveGroup '' c.groups A n := by
  unfold groups
  rw [groupInputs_move hp hm, hp]
  exact Motion.mergeOutput_move M.moveCand_injective _ _ _

end RepairCtx

end IsotropicDrift.Construction

end
