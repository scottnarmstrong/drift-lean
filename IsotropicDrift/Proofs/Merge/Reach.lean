/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Merge
import Mathlib.Data.Set.Card

/-!
# Finite searches in the joining graph

The balls reachable in a bounded number of joins detect whether a component exceeds the cap.
-/

@[expose] public section

namespace IsotropicDrift.Construction

open Set
open scoped ENat

variable {d : ℕ} {ι : Type*} {D : ℝ} {F : Set (MBall d ι)} {A B C : MBall d ι}
variable {W : ℕ}

/-- The balls reachable from the seed by at most the given number of joins. -/
def joinReach (D : ℝ) (F : Set (MBall d ι)) (B : MBall d ι) : ℕ → Set (MBall d ι)
  | 0 => {B}
  | n + 1 => joinReach D F B n ∪ {C ∈ F | ∃ A ∈ joinReach D F B n, IsJoined D A C}

theorem isJoined_comm : IsJoined D A B ↔ IsJoined D B A := by
  unfold IsJoined
  rw [PDE.vecEuclideanNorm_sub_comm A.center B.center, add_comm A.radius B.radius]

theorem mem_joinComponent_self : B ∈ joinComponent D F B := Relation.ReflTransGen.refl

theorem joinComponent_subset (hB : B ∈ F) : joinComponent D F B ⊆ F := by
  intro C hC
  change Relation.ReflTransGen (fun a b => b ∈ F ∧ IsJoined D a b) B C at hC
  cases hC with
  | refl => exact hB
  | tail _ h => exact h.1

theorem joinComponent_eq (hB : B ∈ F) (hC : C ∈ joinComponent D F B) :
    joinComponent D F C = joinComponent D F B := by
  have forward : Relation.ReflTransGen (fun a b => b ∈ F ∧ IsJoined D a b) B C := hC
  have backward : Relation.ReflTransGen (fun a b => b ∈ F ∧ IsJoined D a b) C B := by
    induction forward with
    | refl => exact .refl
    | tail h edge ih =>
      have hA := joinComponent_subset hB h
      exact (ih h).head ⟨hA, isJoined_comm.mp edge.2⟩
  exact Subset.antisymm (fun _ h => forward.trans h) (fun _ h => backward.trans h)

theorem joinComponent_eq_singleton_or_nontrivial :
    joinComponent D F B = {B} ∨ (joinComponent D F B).Nontrivial := by
  by_cases h : (joinComponent D F B).Nontrivial
  · exact Or.inr h
  · exact Or.inl (eq_singleton_iff_unique_mem.mpr
      ⟨mem_joinComponent_self, fun _ hC => (not_nontrivial_iff.mp h) hC mem_joinComponent_self⟩)

theorem joinReach_subset_succ (n : ℕ) : joinReach D F B n ⊆ joinReach D F B (n + 1) :=
  subset_union_left

theorem mem_joinReach_self (n : ℕ) : B ∈ joinReach D F B n := by
  induction n with
  | zero => exact mem_singleton B
  | succ n ih => exact joinReach_subset_succ n ih

theorem joinReach_subset_component (n : ℕ) : joinReach D F B n ⊆ joinComponent D F B := by
  induction n with
  | zero => exact singleton_subset_iff.mpr mem_joinComponent_self
  | succ n ih =>
    rintro C (hC | ⟨hC, A, hA, hAC⟩)
    exacts [ih hC, Relation.ReflTransGen.tail (ih hA) ⟨hC, hAC⟩]

private theorem joinReach_eq_component_of_stable {n : ℕ}
    (h : joinReach D F B n = joinReach D F B (n + 1)) :
    joinReach D F B n = joinComponent D F B := by
  apply (joinReach_subset_component n).antisymm
  intro C hC
  change Relation.ReflTransGen (fun a b => b ∈ F ∧ IsJoined D a b) B C at hC
  induction hC with
  | refl => exact mem_joinReach_self n
  | tail _ edge ih =>
    rw [h]
    exact Or.inr ⟨edge.1, _, ih, edge.2⟩

private theorem joinReach_encard_ge (n : ℕ)
    (h : joinReach D F B n ≠ joinComponent D F B) : (↑(n + 1) : ℕ∞) ≤ (joinReach D F B n).encard := by
  induction n with
  | zero => simp [joinReach]
  | succ n ih =>
    by_cases hfin : (joinReach D F B (n + 1)).Finite
    · have hne : joinReach D F B n ≠ joinReach D F B (n + 1) := by
        intro he
        exact h (he.symm.trans (joinReach_eq_component_of_stable he))
      have hsub := joinReach_subset_succ (D := D) (F := F) (B := B) n
      have hlt := (hfin.subset hsub).encard_lt_encard (ssubset_of_subset_of_ne hsub hne)
      have hle := ih (fun he => hne (hsub.antisymm (he ▸ joinReach_subset_component (n + 1))))
      simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_add_one_le_iff.mpr (hle.trans_lt hlt)
    · rw [Set.Infinite.encard_eq hfin]
      exact le_top

theorem joinReach_eq_component_of_encard_le {n : ℕ}
    (hn : (joinComponent D F B).encard ≤ (↑(n + 1) : ℕ∞)) :
    joinReach D F B n = joinComponent D F B := by
  by_contra hne
  have hsub := joinReach_subset_component (D := D) (F := F) (B := B) n
  have hfin := (finite_of_encard_le_coe hn).subset hsub
  have hlt := hfin.encard_lt_encard (ssubset_of_subset_of_ne hsub hne)
  exact (not_lt_of_ge hn) ((joinReach_encard_ge n hne).trans_lt hlt)

theorem isOverCap_mono {S T : Set (MBall d ι)} (hST : S ⊆ T) :
    IsOverCap W S → IsOverCap W T := by
  rintro ⟨s, hs, hw⟩
  exact ⟨s, hs.trans hST, hw⟩

theorem encard_le_of_not_overCap {S : Set (MBall d ι)}
    (hp : ∀ B ∈ S, 1 ≤ B.weight) (h : ¬ IsOverCap W S) : S.encard ≤ (W : ℕ∞) := by
  by_contra! ho
  obtain ⟨T, hTS, hcard⟩ := exists_subset_encard_eq (ENat.natCast_add_one_le_iff.mpr ho)
  have hfin := finite_of_encard_eq_coe (k := W + 1) (by simpa only [Nat.cast_add, Nat.cast_one] using hcard)
  classical
  have hsize : hfin.toFinset.card = W + 1 := by
    apply Nat.cast_injective (R := ℕ∞)
    rw [← hfin.encard_eq_coe_toFinset_card, hcard, Nat.cast_add, Nat.cast_one]
  refine h ⟨hfin.toFinset, by simpa only [Finite.coe_toFinset] using hTS, ?_⟩
  have hw : hfin.toFinset.card ≤ ∑ B ∈ hfin.toFinset, B.weight := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_le_sum fun B (hB : B ∈ hfin.toFinset) =>
        hp B (hTS (hfin.mem_toFinset.mp hB)))
  omega

theorem joinReach_cap (hB : B ∈ F) (hp : ∀ A ∈ F, 1 ≤ A.weight) :
    IsOverCap W (joinReach D F B W) ∨
      (joinReach D F B W = joinComponent D F B ∧ ¬ IsOverCap W (joinComponent D F B)) := by
  by_cases h : IsOverCap W (joinReach D F B W)
  · exact Or.inl h
  · have hcard := encard_le_of_not_overCap (W := W)
      (fun A hA => hp A (joinComponent_subset hB (joinReach_subset_component W hA))) h
    have he : joinReach D F B W = joinComponent D F B := by
      by_contra hne
      exact (not_lt_of_ge hcard) ((show (W : ℕ∞) < (↑(W + 1) : ℕ∞) by exact_mod_cast Nat.lt_succ_self W).trans_le
        (joinReach_encard_ge W hne))
    exact Or.inr ⟨he, he ▸ h⟩

end IsotropicDrift.Construction
