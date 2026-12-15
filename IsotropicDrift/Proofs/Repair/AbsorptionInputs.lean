/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.Repair.InputGeometry
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Merge.Reach

/-!
# Inputs of successive absorption merges

Each absorption step adds a new generation of label tags. Its tags are disjoint from the ancestry
already present, even when the same centers occur in the two families (Section 13).
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem mergeOutput_ancestry_subset {ι : Type*} {F : Set (MBall d ι)} {D : ℝ} {W : ℕ} :
    ∀ B ∈ mergeOutput D W F, B.ancestry ⊆ ⋃ C ∈ F, C.ancestry := by
  suffices ∀ j B, B ∈ mergeRoundsFn D W F j → B.ancestry ⊆ ⋃ C ∈ F, C.ancestry by
    exact fun B hB => this _ B hB
  intro j
  induction j with
  | zero => exact fun B hB x hx => mem_iUnion₂.mpr ⟨B, hB, hx⟩
  | succ j ih =>
    rintro B ⟨C, hC, _, ⟨_, rfl⟩ | ⟨_, hm⟩⟩
    · exact ih _ hC
    · rw [hm.2.2]
      intro x hx
      obtain ⟨A, hA, hAx⟩ := mem_iUnion₂.mp hx
      exact ih A (joinComponent_subset hC hA) hAx

private theorem mergeOutput_input {ι : Type*} {F : Set (MBall d ι)} {D u : ℝ} {W : ℕ}
    (hD : 1 ≤ D) (hF : IsMergeInput u F) :
    IsMergeInput ((4 * D + 4) ^ (W - 1) * u) (mergeOutput D W F) :=
  (mergeRoundsFn_input (W := W) hD hF _).1

private theorem label_inputs (c : RepairCtx d) (n k : ℕ)
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels) {u : ℝ}
    (hu : 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n ≤ u) :
    IsMergeInput u {b | ∃ β ∈ (c.st n).labels, β.generation = k ∧ b = RepairCtx.labelBall β} := by
  let F := {β ∈ (c.st n).labels | β.generation = k}
  change IsMergeInput u {b | ∃ β ∈ (c.st n).labels, β.generation = k ∧ b = RepairCtx.labelBall β}
  have hF : {b | ∃ β ∈ (c.st n).labels, β.generation = k ∧ b = RepairCtx.labelBall β} =
      RepairCtx.labelBall '' F := by
    ext b
    constructor
    · rintro ⟨β, hβ, hk, rfl⟩
      exact ⟨β, ⟨hβ, hk⟩, rfl⟩
    · rintro ⟨β, ⟨hβ, hk⟩, rfl⟩
      exact ⟨β, hβ, hk, rfl⟩
  rw [hF]
  have hpos : 0 ≤ cRad d := by unfold cRad; positivity
  have hB (β : Label d) (hβ : β ∈ F) :
      0 ≤ (RepairCtx.labelBall β).radius ∧ (RepairCtx.labelBall β).radius ≤ u := by
    obtain ⟨_, hgen, hgn⟩ := hH.1.1 β hβ.1
    have hb := ((hH.2.2.1 β hβ.1).2).trans
      (oldRadius_mono c.p.S (by omega : 1 ≤ β.generation) hgn)
    refine ⟨mul_nonneg (by norm_num) (mul_nonneg hpos (hH.1.1 β hβ.1).1.le), ?_⟩
    exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans (by simpa only [mul_assoc] using hu)
  refine ⟨?_, ?_, finite_meeting_of_finite_centers (u := u) ?_ ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact ⟨(hB β hβ).1, (hB β hβ).2, le_rfl, singleton_nonempty _⟩
  · rintro _ ⟨β, _, rfl⟩ _ ⟨β', _, rfl⟩ hne
    change Disjoint ({Sum.inr β} : Set (Record d ⊕ Label d)) {Sum.inr β'}
    rw [Set.disjoint_singleton_right, Set.mem_singleton_iff]
    exact fun h => hne (congrArg RepairCtx.labelBall (Sum.inr.inj h).symm)
  · rintro _ ⟨β, hβ, rfl⟩
    exact (hB β hβ).2
  · intro M
    refine ((hH.1.2 (Metric.closedBall 0 M) Metric.isBounded_closedBall).image
      RepairCtx.labelBall).subset ?_
    rintro _ ⟨⟨β, hβ, rfl⟩, hM⟩
    change ‖β.center‖ ≤ M at hM
    exact ⟨β, ⟨hβ.1, Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hM)⟩, rfl⟩

private theorem reset_weights {ι : Type*} {F : Set (MBall d ι)} {u : ℝ}
    (hF : IsMergeInput u F) :
    IsMergeInput u ((fun b : MBall d ι => ({ b with weight := 1 } : MBall d ι)) '' F) := by
  refine ⟨?_, ?_, finite_meeting_of_finite_centers (u := u) ?_
    (finite_centers_image (fun b => { b with weight := 1 }) (fun _ => rfl)
      hF.finite_centers Subset.rfl)⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact ⟨(hF.1 B hB).1, (hF.1 B hB).2.1, le_rfl, (hF.1 B hB).2.2.2⟩
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ hne
    change Disjoint B.ancestry C.ancestry
    exact hF.2.1 hB hC (fun he => hne (by rw [he]))
  · rintro _ ⟨B, hB, rfl⟩
    exact (hF.1 B hB).2.1

private theorem mergeInput_union {ι : Type*} {F G : Set (MBall d ι)} {u : ℝ}
    (hF : IsMergeInput u F) (hG : IsMergeInput u G)
    (hcross : ∀ ⦃B⦄, B ∈ F → ∀ ⦃C⦄, C ∈ G → Disjoint B.ancestry C.ancestry) :
    IsMergeInput u (F ∪ G) := by
  refine ⟨fun B hB => hB.elim (hF.1 B) (hG.1 B), hF.2.1.union hG.2.1 ?_, ?_⟩
  · intro B hB C hC _
    exact hcross hB hC
  · intro E hE
    exact ((hF.2.2 E hE).union (hG.2.2 E hE)).subset fun B ⟨hB, hm⟩ =>
      hB.elim (fun h => Or.inl ⟨h, hm⟩) (fun h => Or.inr ⟨h, hm⟩)

private theorem absorption_input (c : RepairCtx d) (n k : ℕ) {F : Set (CoreBall d)} {u : ℝ}
    (hF : IsMergeInput u F)
    (hL : IsMergeInput u
      {b | ∃ β ∈ (c.st n).labels, β.generation = k ∧ b = RepairCtx.labelBall β})
    (hgen : ∀ b ∈ F, ∀ β : Label d, Sum.inr β ∈ b.ancestry → β.generation < k) :
    IsMergeInput u
      ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' F ∪
        {b | ∃ β ∈ (c.st n).labels, β.generation = k ∧ b = RepairCtx.labelBall β}) := by
  apply mergeInput_union (reset_weights hF) hL
  rintro _ ⟨B, hB, rfl⟩ _ ⟨β, _, hk, rfl⟩
  change Disjoint B.ancestry {Sum.inr β}
  rw [Set.disjoint_singleton_right]
  exact fun hb => (hgen B hB β hb).ne hk

/-- All the stages of the absorption argument carry the bound from Section 13 and have label tags
only from generations already processed in Section 13. -/
theorem coresAfter_input_and_absorption (c : RepairCtx d) (n : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hCore : IsMergeInput u (c.coreInputs (c.activeAfter n) n))
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hLabel : 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n ≤ u)
    (i : ℕ) :
    IsMergeInput ((28 : ℝ) ^ (c.p.capW0 n - 1 + i * (c.p.capW1 n - 1)) * u)
        (c.coresAfter (c.activeAfter n) n i) ∧
      IsMergeInput ((28 : ℝ) ^ (c.p.capW0 n - 1 + i * (c.p.capW1 n - 1)) * u)
        ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' c.coresAfter (c.activeAfter n) n i ∪
          {b | ∃ β ∈ (c.st n).labels, β.generation = max 9 (n - 3) + i ∧ b = RepairCtx.labelBall β}) := by
  let s (j : ℕ) := (28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u
  have hLabel' (j : ℕ) : IsMergeInput (s j)
      {b | ∃ β ∈ (c.st n).labels, β.generation = max 9 (n - 3) + j ∧ b = RepairCtx.labelBall β} :=
    (label_inputs c n _ hH hLabel).mono Subset.rfl (by
      dsimp only [s]
      exact le_mul_of_one_le_left hu (one_le_pow₀ (by norm_num)))
  have H (j : ℕ) : IsMergeInput (s j) (c.coresAfter (c.activeAfter n) n j) ∧
      (∀ b ∈ c.coresAfter (c.activeAfter n) n j,
        ∀ β : Label d, Sum.inr β ∈ b.ancestry → β.generation < max 9 (n - 3) + j) := by
    induction j with
    | zero =>
      constructor
      · simpa only [s, Nat.zero_mul, Nat.add_zero, RepairCtx.coresAfter,
          show (4 * 6 + 4 : ℝ) = 28 by norm_num] using
          (mergeOutput_input (W := c.p.capW0 n) (show (1 : ℝ) ≤ 6 by norm_num) hCore)
      · intro b hb β hβ
        obtain ⟨B, hB, hβB⟩ := mem_iUnion₂.mp (mergeOutput_ancestry_subset b hb hβ)
        obtain ⟨q, _, _, _, y, r, _, rfl⟩ := hB
        change Sum.inr β ∈ ({Sum.inl q} : Set (Record d ⊕ Label d)) at hβB
        cases mem_singleton_iff.mp hβB
    | succ j ih =>
      have hin := absorption_input c n _ ih.1 (hLabel' j) ih.2
      constructor
      · have h := mergeOutput_input (W := c.p.capW1 n) (show (1 : ℝ) ≤ 6 by norm_num) hin
        have hs : (4 * 6 + 4 : ℝ) ^ (c.p.capW1 n - 1) * s j = s (j + 1) := by
          unfold s
          rw [show (4 * 6 + 4 : ℝ) = 28 by norm_num, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
          rw [pow_add (28 : ℝ) (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1))]
          ac_rfl
        rw [hs] at h
        exact h.mono (fun _ hb => hb.1) le_rfl
      · intro b hb β hβ
        have hb' : b ∈ mergeOutput 6 (c.p.capW1 n) _ := hb.1
        obtain ⟨B, hB, hβB⟩ := mem_iUnion₂.mp (mergeOutput_ancestry_subset b hb' hβ)
        rcases hB with ⟨B, hB, rfl⟩ | ⟨β', _, hk, rfl⟩
        · exact (ih.2 B hB β hβB).trans (Nat.lt_succ_self _)
        · have he : β = β' := Sum.inr.inj (mem_singleton_iff.mp hβB)
          rw [he, hk]
          exact Nat.lt_succ_self _
  exact ⟨(H i).1, absorption_input c n _ (H i).1 (hLabel' i) (H i).2⟩

end IsotropicDrift.Construction
