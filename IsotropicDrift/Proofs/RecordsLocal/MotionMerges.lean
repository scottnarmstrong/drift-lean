/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsLocal.Motion

/-!
# The cores, candidates and groups of two histories related by a motion (Section 13)
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace RecordsMotion

variable {n k : ℕ} {c c' : RepairCtx d} {e : PDE.Vec d ≃ₜ PDE.Vec d}
  (M : RecordsMotion n c c' e)

include M

theorem capW0_eq (k : ℕ) : c'.p.capW0 k = c.p.capW0 k :=
  congrArg (fun q : ConstructionParams d => q.capW0 k) M.p

theorem capW1_eq (k : ℕ) : c'.p.capW1 k = c.p.capW1 k :=
  congrArg (fun q : ConstructionParams d => q.capW1 k) M.p

theorem coreInputs_eq (A : Set (Record d)) (k : ℕ) :
    c'.coreInputs (motionRecord e '' A) k = motionCore e '' c.coreInputs A k := by
  ext b
  obtain ⟨b, rfl⟩ := (motionCore e).surjective b
  rw [(motionCore e).injective.mem_set_image]
  have key (q : Record d) (y : PDE.Vec d) (r : ℝ) :
      motionCore e b = ⟨e y, 2.3 * r, 1, {Sum.inl (motionRecord e q)}⟩ ↔
        b = ⟨y, 2.3 * r, 1, {Sum.inl q}⟩ := by
    have h : (⟨e y, 2.3 * r, 1, {Sum.inl (motionRecord e q)}⟩ : CoreBall d) =
        motionCore e ⟨y, 2.3 * r, 1, {Sum.inl q}⟩ := by
      change _ = (⟨e y, 2.3 * r, 1,
        Equiv.sumCongr (motionRecord e) (motionLabel e) '' {Sum.inl q}⟩ : CoreBall d)
      rw [image_singleton]
      rfl
    rw [h, (motionCore e).injective.eq_iff]
  constructor
  · rintro ⟨q', ⟨q, hq, rfl⟩, h1, h2, y', r, hy, hb⟩
    obtain ⟨y, rfl⟩ := e.surjective y'
    exact ⟨q, hq, h1, h2, y, r, (M.isLeastBallOf_iff q y r).mp hy, (key q y r).mp hb⟩
  · rintro ⟨q, hq, h1, h2, y, r, hy, hb⟩
    exact ⟨motionRecord e q, mem_image_of_mem _ hq, h1, h2, e y, r,
      (M.isLeastBallOf_iff q y r).mpr hy, (key q y r).mpr hb⟩

omit M in
theorem labelBall_eq (β : Label d) :
    RepairCtx.labelBall (motionLabel e β) = motionCore e (RepairCtx.labelBall β) := by
  change _ = (⟨e β.center, 6 * (cRad d * β.radius), 1,
    Equiv.sumCongr (motionRecord e) (motionLabel e) '' {Sum.inr β}⟩ : CoreBall d)
  rw [image_singleton]
  rfl

theorem absorb_eq (hk : k ≤ n) (j : ℕ) (cur : Set (CoreBall d)) :
    c'.absorb k j (motionCore e '' cur) = motionCore e '' c.absorb k j cur := by
  have hin : (fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) ''
        (motionCore e '' cur) ∪
        {b | ∃ β ∈ (c'.st k).labels, β.generation = j ∧ b = RepairCtx.labelBall β} =
      motionCore e '' ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' cur ∪
        {b | ∃ β ∈ (c.st k).labels, β.generation = j ∧ b = RepairCtx.labelBall β}) := by
    rw [image_union]
    congr 1
    · rw [image_image, image_image]
      rfl
    · rw [M.labels k hk]
      ext b
      constructor
      · rintro ⟨β', ⟨β, hβ, rfl⟩, hj, rfl⟩
        exact ⟨_, ⟨β, hβ, hj, rfl⟩, (labelBall_eq β).symm⟩
      · rintro ⟨_, ⟨β, hβ, hj, rfl⟩, rfl⟩
        exact ⟨_, mem_image_of_mem _ hβ, hj, (labelBall_eq β).symm⟩
  have hout : mergeOutput 6 (c'.p.capW1 k)
        ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' (motionCore e '' cur) ∪
          {b | ∃ β ∈ (c'.st k).labels, β.generation = j ∧ b = RepairCtx.labelBall β}) =
      motionCore e '' mergeOutput 6 (c.p.capW1 k)
        ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' cur ∪
          {b | ∃ β ∈ (c.st k).labels, β.generation = j ∧ b = RepairCtx.labelBall β}) := by
    rw [hin, M.capW1_eq]
    exact motionBall_mergeOutput M.norm _ _ _ _
  ext b
  obtain ⟨b, rfl⟩ := (motionCore e).surjective b
  rw [(motionCore e).injective.mem_set_image]
  unfold RepairCtx.absorb
  rw [hout]
  refine and_congr (motionCore e).injective.mem_set_image ⟨?_, ?_⟩
  · rintro ⟨q, a, ha, hq⟩
    cases a with
    | inl a => exact ⟨a, ha⟩
    | inr a => exact (Sum.inr_ne_inl hq).elim
  · rintro ⟨q, hq⟩
    exact ⟨motionRecord e q, Sum.inl q, hq, rfl⟩

theorem coresAfter_eq (hk : k ≤ n) (A : Set (Record d)) (i : ℕ) :
    c'.coresAfter (motionRecord e '' A) k i = motionCore e '' c.coresAfter A k i := by
  induction i with
  | zero =>
    change mergeOutput 6 (c'.p.capW0 k) (c'.coreInputs (motionRecord e '' A) k) = _
    rw [M.coreInputs_eq, M.capW0_eq]
    exact motionBall_mergeOutput M.norm _ _ _ _
  | succ i ih =>
    change c'.absorb k (max 9 (k - 3) + i) (c'.coresAfter (motionRecord e '' A) k i) = _
    rw [ih, M.absorb_eq hk]
    rfl

theorem cores_eq (hk : k ≤ n) (A : Set (Record d)) :
    c'.cores (motionRecord e '' A) k = motionCore e '' c.cores A k :=
  M.coresAfter_eq hk _ _

theorem candInputs_eq (hk : k ≤ n) (A : Set (Record d)) :
    c'.candInputs (motionRecord e '' A) k = motionCand e '' c.candInputs A k := by
  have key (co : CoreBall d) :
      (⟨(motionCore e co).center, max (c'.p.S.r k ^ (2.1 * c'.p.K.tau c'.p.α) *
          c'.p.S.r (k + 1 - 9))
        (c'.p.S.r k ^ (0.20 * c'.p.K.tau c'.p.α) * (motionCore e co).radius), 1,
        {motionCore e co}⟩ : CandBall d) =
      motionCand e ⟨co.center, max (c.p.S.r k ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (k + 1 - 9))
        (c.p.S.r k ^ (0.20 * c.p.K.tau c.p.α) * co.radius), 1, {co}⟩ := by
    have hr : max (c'.p.S.r k ^ (2.1 * c'.p.K.tau c'.p.α) * c'.p.S.r (k + 1 - 9))
          (c'.p.S.r k ^ (0.20 * c'.p.K.tau c'.p.α) * co.radius) =
        max (c.p.S.r k ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (k + 1 - 9))
          (c.p.S.r k ^ (0.20 * c.p.K.tau c.p.α) * co.radius) :=
      congrArg (fun q : ConstructionParams d =>
        max (q.S.r k ^ (2.1 * q.K.tau q.α) * q.S.r (k + 1 - 9))
          (q.S.r k ^ (0.20 * q.K.tau q.α) * co.radius)) M.p
    change _ = (⟨e co.center, _, 1, motionCore e '' {co}⟩ : CandBall d)
    rw [image_singleton, ← hr]
    rfl
  ext b
  constructor
  · rintro ⟨co', hco, rfl⟩
    rw [M.cores_eq hk] at hco
    obtain ⟨co, hco, rfl⟩ := hco
    exact ⟨_, ⟨co, hco, rfl⟩, (key co).symm⟩
  · rintro ⟨_, ⟨co, hco, rfl⟩, rfl⟩
    exact ⟨motionCore e co, by rw [M.cores_eq hk]; exact mem_image_of_mem _ hco,
      (key co).symm⟩

theorem candidates_eq (hk : k ≤ n) (A : Set (Record d)) :
    c'.candidates (motionRecord e '' A) k = motionCand e '' c.candidates A k := by
  unfold RepairCtx.candidates
  rw [M.candInputs_eq hk, M.capW0_eq,
    show c'.p.K.rSep = c.p.K.rSep from congrArg (fun q : ConstructionParams d => q.K.rSep) M.p]
  exact motionBall_mergeOutput M.norm _ _ _ _

theorem vetoes_iff (hk : k ≤ n) (A : Set (Record d)) (q : Record d) (α : CandBall d) :
    c'.Vetoes (motionRecord e '' A) k (motionRecord e q) (motionCand e α) ↔
      c.Vetoes A k q α := by
  refine and_congr (motionRecord e).injective.mem_set_image (and_congr Iff.rfl ?_)
  rw [M.exists_isBase_iff]
  refine exists_congr fun B => and_congr_right fun _ => ?_
  have hB : eBall (motionCand e α).center (6 * (cRad d * (motionCand e α).radius)) =
      e '' eBall α.center (6 * (cRad d * α.radius)) := (M.image_eBall _ _).symm
  rw [hB, M.regionAt_eq hk, M.regionAt_eq hk, ← image_inter e.injective, image_nonempty]

omit M in
theorem qualifies_iff (k : ℕ) (α : CandBall d) :
    Qualifies k (motionCand e α) ↔ Qualifies k α := by
  constructor
  · rintro ⟨co', ⟨co, hco, rfl⟩, q', ⟨x, hx, hq⟩, ht⟩
    cases x with
    | inl q =>
      cases Sum.inl_injective hq
      exact ⟨co, hco, q, hx, ht⟩
    | inr β => exact (Sum.inr_ne_inl hq).elim
  · rintro ⟨co, hco, q, hq, ht⟩
    exact ⟨motionCore e co, mem_image_of_mem _ hco, motionRecord e q, ⟨Sum.inl q, hq, rfl⟩, ht⟩

theorem groupInputs_eq (hk : k ≤ n) (A : Set (Record d)) :
    c'.groupInputs (motionRecord e '' A) k = motionGroup e '' c.groupInputs A k := by
  have key (α : CandBall d) :
      (⟨(motionCand e α).center,
        2 * c'.p.S.bigL k ^ (-(1 / 4 : ℝ)) * c'.p.S.r (k + 1),
        (motionCand e α).ancestry.ncard, {motionCand e α}⟩ : GroupBall d) =
      motionGroup e ⟨α.center, 2 * c.p.S.bigL k ^ (-(1 / 4 : ℝ)) * c.p.S.r (k + 1),
        α.ancestry.ncard, {α}⟩ := by
    have hr : 2 * c'.p.S.bigL k ^ (-(1 / 4 : ℝ)) * c'.p.S.r (k + 1) =
        2 * c.p.S.bigL k ^ (-(1 / 4 : ℝ)) * c.p.S.r (k + 1) :=
      congrArg (fun q : ConstructionParams d =>
        2 * q.S.bigL k ^ (-(1 / 4 : ℝ)) * q.S.r (k + 1)) M.p
    have hw : (motionCand e α).ancestry.ncard = α.ancestry.ncard :=
      ncard_image_of_injective _ (motionCore e).injective
    change _ = (⟨e α.center, _, _, motionCand e '' {α}⟩ : GroupBall d)
    rw [image_singleton, hr, hw]
    rfl
  have hveto (α : CandBall d) :
      (∃ q, c'.Vetoes (motionRecord e '' A) k q (motionCand e α)) ↔
        ∃ q, c.Vetoes A k q α := by
    constructor
    · rintro ⟨q', h⟩
      obtain ⟨q, rfl⟩ := (motionRecord e).surjective q'
      exact ⟨q, (M.vetoes_iff hk A q α).mp h⟩
    · rintro ⟨q, h⟩
      exact ⟨motionRecord e q, (M.vetoes_iff hk A q α).mpr h⟩
  ext b
  constructor
  · rintro ⟨h9, α', hα, hq, hv, rfl⟩
    rw [M.candidates_eq hk] at hα
    obtain ⟨α, hα, rfl⟩ := hα
    exact ⟨_, ⟨h9, α, hα, (qualifies_iff k α).mp hq, fun h => hv ((hveto α).mpr h), rfl⟩,
      (key α).symm⟩
  · rintro ⟨_, ⟨h9, α, hα, hq, hv, rfl⟩, rfl⟩
    exact ⟨h9, motionCand e α, by rw [M.candidates_eq hk]; exact mem_image_of_mem _ hα,
      (qualifies_iff k α).mpr hq, fun h => hv ((hveto α).mp h), (key α).symm⟩

theorem groups_eq (hk : k ≤ n) (A : Set (Record d)) :
    c'.groups (motionRecord e '' A) k = motionGroup e '' c.groups A k := by
  unfold RepairCtx.groups
  rw [M.groupInputs_eq hk, M.capW0_eq]
  exact motionBall_mergeOutput M.norm _ _ _ _

omit M in
theorem groupCores_eq (γ : GroupBall d) :
    groupCores (motionGroup e γ) = motionCore e '' groupCores γ := by
  change (⋃ α ∈ motionCand e '' γ.ancestry, α.ancestry) = _
  rw [biUnion_image, groupCores, image_iUnion₂]
  rfl

omit M in
theorem groupRecords_eq (γ : GroupBall d) :
    groupRecords (motionGroup e γ) = motionRecord e '' groupRecords γ := by
  ext q
  obtain ⟨q, rfl⟩ := (motionRecord e).surjective q
  rw [(motionRecord e).injective.mem_set_image]
  change (∃ co ∈ groupCores (motionGroup e γ), Sum.inl (motionRecord e q) ∈ co.ancestry) ↔
    ∃ co ∈ groupCores γ, Sum.inl q ∈ co.ancestry
  rw [groupCores_eq, exists_mem_image]
  refine exists_congr fun co => and_congr_right fun _ => ?_
  exact (Equiv.sumCongr (motionRecord e) (motionLabel e)).injective.mem_set_image
    (a := Sum.inl q)

end RecordsMotion

end IsotropicDrift.Construction

end
