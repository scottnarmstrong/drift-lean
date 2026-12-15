/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import Mathlib.Data.Nat.Basic

/-!
# Generation recursion for orthogonal insertion
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem insertionSteps_succ_top (t : ℝ) (L : Set (LBall d)) (n k : ℕ)
    (hn : ∀ c ∈ L, c.label.generation ≤ n) :
    insertionSteps t L (n + 1) (k + 1) = insertionSteps t L n k := by
  induction k with
  | zero =>
    simp only [insertionSteps, empty_union, image_empty]
    apply eq_empty_iff_forall_notMem.mpr
    rintro Q ⟨_, c, hc, hg, _⟩
    have := hn c hc
    omega
  | succ k ih =>
    rw [insertionSteps.eq_2 t L (n + 1) (k + 1), insertionSteps.eq_2 t L n k, ih]
    have hlt : k + 1 ≤ n + 1 ↔ k ≤ n := by omega
    have hsub : n + 1 - (k + 1) = n - k := by omega
    simp only [hlt, hsub]

private theorem insertionFrom_succ_top (t : ℝ) (L : Set (LBall d)) (n : ℕ)
    (hn : ∀ c ∈ L, c.label.generation ≤ n) :
    insertionFrom t L (n + 1) = insertionFrom t L n :=
  insertionSteps_succ_top t L n (n + 1) hn

private theorem insertionFrom_eq_of_le (t : ℝ) (L : Set (LBall d)) {n m : ℕ}
    (hn : ∀ c ∈ L, c.label.generation ≤ n) (hm : n ≤ m) :
    insertionFrom t L m = insertionFrom t L n := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [insertionFrom_succ_top t L m (fun c hc => (hn c hc).trans hm), ih]

/-- Independence of the starting generation. -/
theorem retained_eq_insertionFrom (t : ℝ) (L : Set (LBall d)) (n : ℕ)
    (hn : ∀ c ∈ L, c.label.generation ≤ n) : retained t L = insertionFrom t L n := by
  ext Q
  constructor
  · rintro ⟨m, hm, hQ⟩
    rcases le_total n m with h | h
    · rwa [insertionFrom_eq_of_le t L hn h] at hQ
    · rwa [insertionFrom_eq_of_le t L hm h]
  · exact fun hQ => ⟨n, hn, hQ⟩

private theorem mem_insertionSteps_iff (t : ℝ) (L : Set (LBall d)) (n k : ℕ)
    (Q : Retained d) :
    Q ∈ insertionSteps t L n k ↔
      ∃ i < k, i ≤ n ∧ ∃ c ∈ L, c.label.generation = n - i ∧
        IsInsertionOutcome t (Retained.ball '' insertionSteps t L n i) c Q := by
  induction k with
  | zero => simp only [insertionSteps, notMem_empty, Nat.not_lt_zero, false_and, exists_false]
  | succ k ih =>
    rw [insertionSteps, mem_union, ih]
    constructor
    · rintro (⟨i, hi, hn, hQc⟩ | ⟨hn, hQc⟩)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hn, hQc⟩
      · exact ⟨k, Nat.lt_succ_self k, hn, hQc⟩
    · rintro ⟨i, hi, hn, hQc⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact Or.inl ⟨i, h, hn, hQc⟩
      · exact Or.inr ⟨hn, hQc⟩

private theorem generation_eq_sub_of_outcome {t : ℝ} {higher : Set (LBall d)}
    {Q : Retained d} {c : LBall d} {n i : ℕ} (hg : c.label.generation = n - i)
    (h : IsInsertionOutcome t higher c Q) : Q.ball.label.generation = n - i :=
  (congrArg Label.generation h.1).trans hg

private theorem image_insertionSteps_eq_higherRetained (t : ℝ) (L : Set (LBall d)) (n k : ℕ)
    (hn : ∀ c ∈ L, c.label.generation ≤ n) (hk : k ≤ n) :
    Retained.ball '' insertionSteps t L n k = higherRetained t L (n - k) := by
  rw [higherRetained, obstacleBalls, retained_eq_insertionFrom t L n hn, insertionFrom]
  ext B
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨i, hi, hin, c, hc, hg, ho⟩ := (mem_insertionSteps_iff t L n k Q).mp hQ
    refine ⟨⟨Q, (mem_insertionSteps_iff t L n (n + 1) Q).mpr
      ⟨i, by omega, hin, c, hc, hg, ho⟩, rfl⟩, ?_⟩
    have hgen := generation_eq_sub_of_outcome hg ho
    omega
  · rintro ⟨⟨Q, hQ, rfl⟩, hgen⟩
    obtain ⟨i, _, hin, c, hc, hg, ho⟩ := (mem_insertionSteps_iff t L n (n + 1) Q).mp hQ
    have heq := generation_eq_sub_of_outcome hg ho
    exact ⟨Q, (mem_insertionSteps_iff t L n k Q).mpr
      ⟨i, by omega, hin, c, hc, hg, ho⟩, rfl⟩

/-- The defining property of the construction: a ball is retained iff the rule permits
it for some member against the retained balls of higher generation (Section 7). -/
theorem mem_retained_iff (t : ℝ) (L : Set (LBall d)) (n : ℕ)
    (hn : ∀ c ∈ L, c.label.generation ≤ n) (Q : Retained d) :
    Q ∈ retained t L ↔
      ∃ c ∈ L, IsInsertionOutcome t (higherRetained t L c.label.generation) c Q := by
  rw [retained_eq_insertionFrom t L n hn, insertionFrom, mem_insertionSteps_iff]
  constructor
  · rintro ⟨i, _, hi, c, hc, hg, ho⟩
    rw [image_insertionSteps_eq_higherRetained t L n i hn hi, ← hg] at ho
    exact ⟨c, hc, ho⟩
  · rintro ⟨c, hc, ho⟩
    have hcn := hn c hc
    let i := n - c.label.generation
    have hi : i ≤ n := Nat.sub_le ..
    have hg : c.label.generation = n - i := by omega
    rw [hg, ← image_insertionSteps_eq_higherRetained t L n i hn hi] at ho
    exact ⟨i, by omega, hi, c, hc, hg, ho⟩

end IsotropicDrift.Construction
