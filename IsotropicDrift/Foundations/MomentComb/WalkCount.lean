/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomTopo.LatticeCone
public import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coordinate counts for the visit estimate -/

public section

open Finset

namespace IsotropicDrift.Foundations.MomentComb

/-- The path count used at Section 14. The walk consists of cells
`x 0,ldots,x n`. Each coordinate is monotone in its own direction, and each
step occurs in one coordinate (the face-sharing rule). The first cell contributes
one value in each coordinate and each step introduces one new coordinate value.
For a leg in the fills, the estimate of the fills bounds each image by `3m`. For a dense leg the
coordinate box bounds each image by `3L+1`. -/
theorem walk_steps_eq_sum_projected_card {d n : ℕ} (x : ℕ → Fin d → ℤ)
    (hmono : ∀ k, MonotoneOn (fun j => x j k) (Set.Iic n) ∨
      AntitoneOn (fun j => x j k) (Set.Iic n))
    (hstep : ∀ j < n, ∃ k, x (j + 1) k ≠ x j k ∧
      ∀ l, l ≠ k → x (j + 1) l = x j l) :
    n + d = ∑ k, ((range (n + 1)).image (fun j => x j k)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : ∀ k, MonotoneOn (fun j => x j k) (Set.Iic n) ∨
        AntitoneOn (fun j => x j k) (Set.Iic n) := by
      intro k
      obtain h | h := hmono k
      · exact Or.inl (h.mono fun j hj => (Set.mem_Iic.mp hj).trans (Nat.le_succ n))
      · exact Or.inr (h.mono fun j hj => (Set.mem_Iic.mp hj).trans (Nat.le_succ n))
    obtain ⟨k₀, hk₀, hothers⟩ := hstep n (Nat.lt_succ_self n)
    let S (k : Fin d) := (range (n + 1)).image (fun j => x j k)
    have hnew : x (n + 1) k₀ ∉ S k₀ := by
      intro h
      obtain ⟨j, hj, he⟩ := mem_image.mp h
      have hle : j ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hj
      obtain ho | ho := hmono k₀
      · have h1 := ho (show j ∈ Set.Iic (n + 1) from hle.trans (Nat.le_succ _))
          (show n ∈ Set.Iic (n + 1) from Nat.le_succ n) hle
        have h2 := ho (show n ∈ Set.Iic (n + 1) from Nat.le_succ n)
          (show n + 1 ∈ Set.Iic (n + 1) from Set.mem_Iic.mpr le_rfl) (Nat.le_succ n)
        exact hk₀ (le_antisymm (he ▸ h1) h2)
      · have h1 := ho (show j ∈ Set.Iic (n + 1) from hle.trans (Nat.le_succ _))
          (show n ∈ Set.Iic (n + 1) from Nat.le_succ n) hle
        have h2 := ho (show n ∈ Set.Iic (n + 1) from Nat.le_succ n)
          (show n + 1 ∈ Set.Iic (n + 1) from Set.mem_Iic.mpr le_rfl) (Nat.le_succ n)
        exact hk₀ (le_antisymm h2 (he ▸ h1))
    have he (k : Fin d) :
        ((range (n + 1 + 1)).image (fun j => x j k)).card =
          (S k).card + if k = k₀ then 1 else 0 := by
      rw [range_add_one, image_insert]
      by_cases h : k = k₀
      · subst k
        exact (card_insert_of_notMem hnew).trans (by simp)
      · have hin : x (n + 1) k ∈ S k := by
          rw [hothers k h]
          exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self n))
        rw [insert_eq_of_mem hin, ite_eq_right h, add_zero]
    have ha : n + d = ∑ k, (S k).card :=
      ih hm (fun j hj => hstep j (hj.trans (Nat.lt_succ_self n)))
    simp_rw [he, sum_add_distrib]
    simp [← ha, Nat.add_right_comm]

/-- The window multiplicity of Section 14. A marked child cell is
centered at fine-grid index `q`. A parent is indexed by its coarse-grid center
`u`, with mesh ratio `L`. An intersection with the closed window `4U` implies
the coordinate inequality in `hmeet`: the pre-rounding upper bound is
`2L+1/2` and the distance is integral. Thus in each coordinate the parent
indices have pairwise distances at most four, giving at most five choices. -/
theorem card_windows_meeting_cell_le {d L : ℕ} (hL : 1 ≤ L)
    (q : Fin d → ℤ) (Q : Finset (Fin d → ℤ))
    (hmeet : ∀ u ∈ Q, ∀ k, |q k - (L : ℤ) * u k| ≤ (2 * L : ℕ)) :
    Q.card ≤ 5 ^ d := by
  classical
  let J (k : Fin d) := Q.image fun u => u k
  have hsub : Q ⊆ Fintype.piFinset J := by
    intro u hu
    exact Fintype.mem_piFinset.mpr fun k => mem_image_of_mem _ hu
  have hcard (k : Fin d) : (J k).card ≤ 5 := by
    apply card_le_of_pairwise_dist_le (J k) 4
    intro x hx y hy
    obtain ⟨u, hu, hux⟩ := mem_image.mp hx
    obtain ⟨v, hv, hvy⟩ := mem_image.mp hy
    rw [← hux, ← hvy]
    have hl : (0 : ℤ) < L := by exact_mod_cast hL
    have h1 := hmeet u hu k
    have h2 := hmeet v hv k
    have h3 : |(L : ℤ) * (u k - v k)| ≤ (L : ℤ) * 4 := by
      rw [mul_sub, ← abs_neg, neg_sub]
      have hs := abs_sub (q k - (L : ℤ) * u k) (q k - (L : ℤ) * v k)
      have he : (q k - (L : ℤ) * u k) - (q k - (L : ℤ) * v k) =
          (L : ℤ) * v k - (L : ℤ) * u k := by ring
      rw [he] at hs
      push_cast at h1 h2
      linarith only [h1, h2, hs]
    rw [abs_mul, abs_of_pos hl] at h3
    exact le_of_mul_le_mul_left h3 hl
  refine (card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _ : Fin d, 5 := prod_le_prod fun k _ => hcard k
    _ = _ := by simp

end IsotropicDrift.Foundations.MomentComb

end
