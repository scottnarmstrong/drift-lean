/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement

/-!
# Generation bookkeeping for the increasing removed sets
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem mem_rebuildSteps {n N k : ℕ} {top prev : Set (LBall d)} {Q : LBall d} :
    Q ∈ rebuildSteps n N top prev k ↔ Q ∈ top ∨
      ∃ l < k, ∃ B ∈ prev, l < N ∧ B.label.generation = N - (l + 1) ∧
        IsRebuilt n (rebuildSteps n N top prev l) B Q := by
  induction k with
  | zero => simp [rebuildSteps]
  | succ k ih =>
    rw [rebuildSteps, mem_union, ih]
    constructor
    · rintro ((ht | ⟨l, hl, h⟩) | h)
      · exact Or.inl ht
      · exact Or.inr ⟨l, Nat.lt_succ_of_lt hl, h⟩
      · exact Or.inr ⟨k, Nat.lt_succ_self k, h⟩
    · rintro (ht | ⟨l, hl, h⟩)
      · exact Or.inl (Or.inl ht)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | rfl
        · exact Or.inl (Or.inr ⟨l, hlt, h⟩)
        · exact Or.inr h

private theorem rebuildSteps_eq_higher {n N k : ℕ} {top prev : Set (LBall d)}
    (htop : ∀ B ∈ top, B.label.generation = N) (hk : k < N) :
    rebuildSteps n N top prev k =
      {C ∈ rebuildPhase n N top prev | N - (k + 1) < C.label.generation} := by
  ext Q
  change Q ∈ rebuildSteps n N top prev k ↔
    Q ∈ rebuildSteps n N top prev N ∧ N - (k + 1) < Q.label.generation
  rw [mem_rebuildSteps, mem_rebuildSteps]
  constructor
  · rintro (ht | ⟨l, hl, B, hB, hlN, hgen, hreb⟩)
    · exact ⟨Or.inl ht, by rw [htop Q ht]; omega⟩
    · refine ⟨Or.inr ⟨l, hlN, B, hB, hlN, hgen, hreb⟩, ?_⟩
      rw [hreb.1, hgen]
      omega
  · rintro ⟨ht | ⟨l, hl, B, hB, hlN, hgen, hreb⟩, hQ⟩
    · exact Or.inl ht
    · rw [hreb.1, hgen] at hQ
      exact Or.inr ⟨l, by omega, B, hB, hlN, hgen, hreb⟩

/-- The defining property of a phase: the balls below the top are those rebuilt against
the balls of the same phase of higher generation (Section 7). -/
theorem rebuildPhase_eq (n N : ℕ) (top prev : Set (LBall d))
    (htop : ∀ B ∈ top, B.label.generation = N) :
    rebuildPhase n N top prev = top ∪
      {B' | ∃ B ∈ prev, B.label.generation < N ∧
        IsRebuilt n {C ∈ rebuildPhase n N top prev | B.label.generation < C.label.generation}
          B B'} := by
  ext Q
  rw [rebuildPhase, mem_rebuildSteps]
  change _ ↔ Q ∈ top ∨ ∃ B ∈ prev, B.label.generation < N ∧ _
  constructor
  · rintro (ht | ⟨l, hl, B, hB, _, hgen, hreb⟩)
    · exact Or.inl ht
    · rw [rebuildSteps_eq_higher htop hl, ← hgen] at hreb
      exact Or.inr ⟨B, hB, by omega, hreb⟩
  · rintro (ht | ⟨B, hB, hlt, hreb⟩)
    · exact Or.inl ht
    · let l := N - (B.label.generation + 1)
      have hl : l < N := by dsimp [l]; omega
      have hgen : B.label.generation = N - (l + 1) := by dsimp [l]; omega
      refine Or.inr ⟨l, hl, B, hB, hl, hgen, ?_⟩
      rwa [rebuildSteps_eq_higher htop hl, ← hgen]

private theorem newTop_upTo {H : Set (Label d)} {n k : ℕ} (hk : n + 1 ≤ k) (c : ℝ) :
    newTop n (upTo H k) c = newTop n H c := by
  have hgen : {β ∈ upTo H k | β.generation = n + 1} = {β ∈ H | β.generation = n + 1} := by
    ext β
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hk⟩, h.2⟩⟩
  unfold newTop
  rw [hgen]

private theorem removedBalls_upTo_of_le (H : Set (Label d)) {n k : ℕ} (hk : n ≤ k) :
    removedBalls H n = removedBalls (upTo H k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [removedBalls, ← ih (Nat.le_of_succ_le hk), enlargementPhases, newTop_upTo hk]

/-- `𝒰_n` is the removed set of `ℋ_n`: it reads only the labels of generation at most `n`
(Section 7). -/
theorem removedBalls_upTo (H : Set (Label d)) (n : ℕ) :
    removedBalls H n = removedBalls (upTo H n) n := by
  exact removedBalls_upTo_of_le H le_rfl

end IsotropicDrift.Construction

end
