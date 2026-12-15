/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! # Interval covers of a finite family of comparisons -/

public section

open Finset Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.MomentComb

/-- The interval cover in Section 14 (e.mom.cover).
`Q i` is the family of cubes at level `i`, and `S i` consists of its sparse cubes.
`l u, r u` are the values at the incoming extremes. `a u, b u` are the endpoints
of the interval on the good set for a sparse cube, or on the enlarged cell for a leaf.
The two legs meet at the dense target or end in the sparse good interval, giving
`hcover`. A child appearing on multiple legs supplies a single interval at its level. -/
theorem comparison_cover {U : Type*} [DecidableEq U] (I : ℕ) (Q S : ℕ → Finset U)
    (child : ℕ → U → Finset U) (l r a b : U → ℝ) (top : U) (x y : ℝ)
    (htop : top ∈ Q I) (hx : x ∈ Icc (l top) (r top)) (hy : y ∈ Icc (l top) (r top))
    (hab : ∀ i u, u ∈ (if i = 0 then Q 0 else S i) → a u ≤ b u)
    (hleaf : ∀ u ∈ Q 0, Icc (l u) (r u) ⊆ Icc (a u) (b u))
    (hchild : ∀ i < I, ∀ u ∈ Q (i + 1), child i u ⊆ Q i)
    (hcover : ∀ i < I, ∀ u ∈ Q (i + 1), l u ≠ r u →
      Icc (l u) (r u) ⊆
        (if u ∈ S (i + 1) then Icc (a u) (b u) else ∅) ∪
          ⋃ v ∈ child i u, Icc (l v) (r v)) :
    |y - x| ≤ (∑ i ∈ range I, ∑ u ∈ S (i + 1), (b u - a u)) +
      ∑ u ∈ Q 0, (b u - a u) := by
  classical
  let D : U → Set ℝ := fun u =>
    if l u = r u then Icc (l u) (r u) else ∅
  let T : ℕ → Set ℝ := fun n => Nat.rec (⋃ u ∈ Q 0, Icc (a u) (b u))
    (fun i prev => prev ∪ ((⋃ u ∈ S (i + 1), Icc (a u) (b u)) ∪ ⋃ u ∈ Q (i + 1), D u)) n
  have hD (u : U) : volume (D u) = 0 := by
    by_cases h : l u = r u <;> simp [D, h]
  have hT : ∀ i ≤ I, ∀ u ∈ Q i, Icc (l u) (r u) ⊆ T i := by
    intro i
    induction i with
    | zero =>
      intro _ u hu z hz
      exact mem_iUnion₂.mpr ⟨u, hu, hleaf u hu hz⟩
    | succ i ih =>
      intro hi u hu z hz
      change z ∈ T i ∪ ((⋃ u ∈ S (i + 1), Icc (a u) (b u)) ∪ ⋃ u ∈ Q (i + 1), D u)
      by_cases h : l u = r u
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨u, hu, by simpa only [D, ite_eq_left h] using hz⟩))
      · rcases hcover i (by omega) u hu h hz with hgood | hk
        · by_cases hs : u ∈ S (i + 1)
          · rw [ite_eq_left hs] at hgood
            exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨u, hs, hgood⟩))
          · rw [ite_eq_right hs] at hgood
            exact hgood.elim
        · obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp hk
          exact Or.inl (ih (by omega) v (hchild i (by omega) u hu hv) hzv)
  have hsum (F : Finset U) (h : ∀ u ∈ F, a u ≤ b u) :
      volume (⋃ u ∈ F, Icc (a u) (b u)) ≤ ENNReal.ofReal (∑ u ∈ F, (b u - a u)) := by
    refine (measure_biUnion_finset_le F _).trans_eq ?_
    simp only [Real.volume_Icc]
    exact (ENNReal.ofReal_sum_of_nonneg (fun u hu => sub_nonneg.mpr (h u hu))).symm
  have hnonneg (i : ℕ) : 0 ≤ ∑ u ∈ S (i + 1), (b u - a u) :=
    sum_nonneg fun u hu => sub_nonneg.mpr (hab (i + 1) u (by simpa using hu))
  have hzero : 0 ≤ ∑ u ∈ Q 0, (b u - a u) :=
    sum_nonneg fun u hu => sub_nonneg.mpr (hab 0 u (by simpa using hu))
  have hbound : ∀ i, volume (T i) ≤
      ENNReal.ofReal ((∑ k ∈ range i, ∑ u ∈ S (k + 1), (b u - a u)) +
        ∑ u ∈ Q 0, (b u - a u)) := by
    intro i
    induction i with
    | zero =>
      change volume (⋃ u ∈ Q 0, Icc (a u) (b u)) ≤ _
      simpa only [sum_range_zero, zero_add] using
        hsum (Q 0) (fun u hu => hab 0 u (by simpa using hu))
    | succ i ih =>
      have hz : volume (⋃ u ∈ Q (i + 1), D u) ≤ 0 := by
        simpa only [hD, sum_const_zero] using
          (measure_biUnion_finset_le (Q (i + 1)) D (μ := volume))
      have hs := hsum (S (i + 1)) (fun u hu => hab (i + 1) u (by simpa using hu))
      change volume (T i ∪ _) ≤ _
      rw [sum_range_succ]
      refine (measure_union_le _ _).trans ?_
      refine (add_le_add ih ((measure_union_le _ _).trans (add_le_add hs hz))).trans_eq ?_
      rw [add_zero, ← ENNReal.ofReal_add (add_nonneg (sum_nonneg fun k _ => hnonneg k) hzero)
        (hnonneg i)]
      congr 1
      ac_rfl
  have hxy : Icc (min x y) (max x y) ⊆ T I :=
    (Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)).trans (hT I le_rfl top htop)
  have hxy' := (measure_mono (μ := volume) hxy).trans (hbound I)
  rw [Real.volume_Icc, max_sub_min_eq_abs] at hxy'
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (sum_nonneg fun k _ => hnonneg k) hzero)).mp hxy'

end IsotropicDrift.Foundations.MomentComb

end
