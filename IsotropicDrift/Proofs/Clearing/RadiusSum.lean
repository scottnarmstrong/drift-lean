/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.RemovalSupport
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Uniform propagation bounds for the clearing recursion -/

public section

open Set
open scoped NNReal

namespace IsotropicDrift.Construction

open PDE IsotropicDrift.Foundations.Clearing

private theorem sum_le_twice_sup_of_gap (s : Finset ℕ) (M : ℕ → ℝ≥0)
    (hgap : ∀ a ∈ s, ∀ b ∈ s, a < b → 0 < M a → 0 < M b → M b ≤ (1 / 2 : ℝ≥0) * M a) :
    ∑ l ∈ s, M l ≤ 2 * s.sup M := by
  classical
  induction s using Finset.induction_on_max_value (fun l : ℕ => OrderDual.toDual l) with
  | empty => simp
  | @insert a s ha hlo ih =>
    have hh := ih (fun x hx y hy => hgap x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
    rw [Finset.sum_insert ha, Finset.sup_insert]
    by_cases hMa : M a = 0
    · simpa only [hMa, zero_add, sup_eq_right.mpr (zero_le : 0 ≤ s.sup M)] using hh
    have hpos : 0 < M a := pos_iff_ne_zero.mpr hMa
    have hle : s.sup M ≤ (1 / 2 : ℝ≥0) * M a := by
      apply Finset.sup_le
      intro b hb
      by_cases hMb : M b = 0
      · rw [hMb]
        exact zero_le
      have hab : a < b :=
        lt_of_le_of_ne (hlo b hb) (fun he => ha (he ▸ hb))
      exact hgap a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb) hab hpos
        (pos_iff_ne_zero.mpr hMb)
    have h : 2 * s.sup M ≤ M a := by
      calc
        _ ≤ 2 * ((1 / 2 : ℝ≥0) * M a) := mul_le_mul_right hle _
        _ = _ := by rw [← mul_assoc]; norm_num
    calc
      _ ≤ M a + M a := add_le_add_right (hh.trans h) _
      _ = 2 * M a := (two_mul _).symm
      _ ≤ 2 * (M a ⊔ s.sup M) := mul_le_mul_right le_sup_left _

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Radius bound for one generation of the removal recursion. -/
theorem removalMaxRadius_le (c : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ) (k : ℕ)
    (S : Set (Vec d)) (l : ℕ) (b : ℝ≥0)
    (h : ∀ i ∈ removalProcessedAt c ρ j k S l, ρ i ≤ b) :
    removalMaxRadius c ρ j k S l ≤ b := by
  classical
  unfold removalMaxRadius
  apply Finset.sup_le
  intro i _
  split
  · rename_i hi
    exact (Real.toNNReal_le_iff_le_coe).mpr (h i hi)
  · exact zero_le

private theorem exists_processed_radius_eq_of_pos (c : ι → Vec d) (ρ : ι → ℝ)
    (j : ι → ℕ) (k : ℕ) (S : Set (Vec d)) (l : ℕ) (hρ : ∀ i, 0 < ρ i)
    (h : 0 < removalMaxRadius c ρ j k S l) :
    ∃ i ∈ removalProcessedAt c ρ j k S l, (removalMaxRadius c ρ j k S l : ℝ) = ρ i := by
  classical
  let f (i : ι) := if i ∈ removalProcessedAt c ρ j k S l then (ρ i).toNNReal else 0
  have hm : removalMaxRadius c ρ j k S l = Finset.univ.sup f := rfl
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sup_empty] at hm
    exact h.ne' hm
  obtain ⟨i, _, hi⟩ := Finset.sup_mem_of_nonempty (f := f) hne
  rw [← hm] at hi
  have hp : i ∈ removalProcessedAt c ρ j k S l := by
    by_contra hf
    exact h.ne' (hi.symm.trans (ite_eq_right hf))
  refine ⟨i, hp, ?_⟩
  rw [← hi, show f i = (ρ i).toNNReal from ite_eq_left hp, Real.coe_toNNReal _ (hρ i).le]

/-- If distinct occupied generations have radius ratio at most one half, the
sum of processed generation maxima is at most twice any common bound. -/
theorem sum_removalMaxRadius_le (c : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ) (k : ℕ)
    (S : Set (Vec d)) (l : ℕ) (b : ℝ≥0) (hl : l ≤ k)
    (hρ : ∀ i, 0 < ρ i) (hgap : ∀ i i', j i < j i' → ρ i ≤ (1 / 2 : ℝ) * ρ i')
    (hB : ∀ a < l, ∀ i ∈ removalProcessedAt c ρ j k S a, ρ i ≤ b) :
    ∑ a ∈ Finset.range l, (removalMaxRadius c ρ j k S a : ℝ) ≤ 2 * b := by
  let M := removalMaxRadius c ρ j k S
  have hMax : (Finset.range l).sup M ≤ b :=
    Finset.sup_le fun a ha => removalMaxRadius_le c ρ j k S a b (hB a (Finset.mem_range.mp ha))
  have hSum := sum_le_twice_sup_of_gap (Finset.range l) M ?_
  · exact_mod_cast hSum.trans (mul_le_mul_right hMax 2)
  · intro a ha a' ha' hlt hpos hpos'
    obtain ⟨i, hi, hMi⟩ := exists_processed_radius_eq_of_pos c ρ j k S a hρ hpos
    obtain ⟨i', hi', hMi'⟩ := exists_processed_radius_eq_of_pos c ρ j k S a' hρ hpos'
    have hdate : j i' < j i := by
      have h₁ : j i = k - (a + 1) := hi.1
      have h₂ : j i' = k - (a' + 1) := hi'.1
      have h₃ := Finset.mem_range.mp ha'
      omega
    have h := hgap i' i hdate
    rw [← hMi, ← hMi'] at h
    exact_mod_cast h

end IsotropicDrift.Construction
