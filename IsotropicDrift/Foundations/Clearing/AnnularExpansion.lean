/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.AnnularTriangular
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Cutoff products and the weighted majorant

Section 4 of an earlier version, proof steps
`e.annular.3` and `e.annular.10`. The explicit triangular current
is bounded by exactly the exponential marker sum on the current date's
balls.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.Clearing

variable {d N : ℕ} {ι : Type*} [Fintype ι]

/-- On a single date the disjoint supports keep the generation cutoff
between zero and one. -/
theorem generationCutoff_mem_Icc
    (date : ι → ℕ) (B : ι → Set (Vec d)) (ζ : ι → Vec d → ℝ)
    (hdisj : ∀ i j, i ≠ j → date i = date j → Disjoint (B i) (B j))
    (hζ : ∀ i x, ζ i x ∈ Icc (0 : ℝ) 1) (hzero : ∀ i x, x ∉ B i → ζ i x = 0)
    (j : ℕ) (x : Vec d) : generationCutoff date ζ j x ∈ Icc (0 : ℝ) 1 := by
  classical
  let t := Finset.univ.filter (fun i => date i = j)
  have hsum₀ : 0 ≤ ∑ i ∈ t, ζ i x := Finset.sum_nonneg (fun i _ => (hζ i x).1)
  have hsum₁ : (∑ i ∈ t, ζ i x) ≤ 1 := by
    by_cases h : ∃ i ∈ t, ζ i x ≠ 0
    · obtain ⟨i, hi, hne⟩ := h
      have hx : x ∈ B i := by by_contra hz; exact hne (hzero i x hz)
      have hz (l : ι) (hl : l ∈ t) (hli : l ≠ i) : ζ l x = 0 := by
        have he : date l = date i := ((Finset.mem_filter.mp hl).2).trans ((Finset.mem_filter.mp hi).2).symm
        exact hzero l x (fun hxl => Set.disjoint_left.mp (hdisj l i hli he) hxl hx)
      rw [Finset.sum_eq_single_of_mem i hi hz]
      exact (hζ i x).2
    · push Not at h
      rw [Finset.sum_eq_zero h]
      exact zero_le_one
  change 0 ≤ 1 - (∑ i ∈ t, ζ i x) ∧ 1 - (∑ i ∈ t, ζ i x) ≤ 1
  exact ⟨sub_nonneg.mpr hsum₁, sub_le_self _ hsum₀⟩

/-- An intervening product of cutoffs in the unit interval again lies
in that interval. -/
theorem interveningCutoff_mem_Icc {θ : ℕ → Vec d → ℝ}
    (hθ : ∀ j x, θ j x ∈ Icc (0 : ℝ) 1) (j k : ℕ) (x : Vec d) :
    interveningCutoff θ j k x ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun l _ => (hθ l x).1),
    Finset.prod_le_one₀ (fun l _ => (hθ l x).1) (fun l _ => (hθ l x).2)⟩

/-- Expanding the grouped generation sum into the sum over older
corrections gives the same current pointwise. -/
theorem incomingCurrent_eq_sum_older
    (date : ι → Fin N) (ζ : ι → Vec d → ℝ) (G₀ : Vec d → Vec d)
    (h : ι → Vec d → Vec d) (j : Fin N) (x : Vec d) :
    let θ := generationCutoff (fun i => (date i).val) ζ
    incomingCurrent (fun i => (date i).val) ζ G₀ h j N x =
      interveningCutoff θ j N x • G₀ x +
        ∑ i ∈ Finset.univ.filter (fun i => j < date i),
          interveningCutoff θ j (date i) x • h i x := by
  classical
  let θ := generationCutoff (fun i => (date i).val) ζ
  let P := fun l => interveningCutoff θ j l x
  change P N • G₀ x +
      (∑ l ∈ Finset.Ioo (j : ℕ) N, P l • ∑ i ∈ Finset.univ.filter (fun i => (date i : ℕ) = l), h i x) =
    P N • G₀ x + ∑ i ∈ Finset.univ.filter (fun i => j < date i), P (date i) • h i x
  apply congrArg (fun a : Vec d => P N • G₀ x + a)
  calc
    _ = ∑ l ∈ Finset.Ioo (j : ℕ) N, ∑ i : ι, if (date i : ℕ) = l then P l • h i x else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.smul_sum, Finset.sum_filter]
    _ = ∑ i : ι, ∑ l ∈ Finset.Ioo (j : ℕ) N, if (date i : ℕ) = l then P l • h i x else 0 :=
      Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : j < date i
      · have hl : (date i : ℕ) ∈ Finset.Ioo (j : ℕ) N :=
          Finset.mem_Ioo.mpr ⟨hi, (date i).isLt⟩
        rw [Finset.sum_eq_single_of_mem _ hl, ite_eq_left rfl, ite_eq_left hi]
        intro l _ hne
        exact ite_eq_right (Ne.symm hne)
      · rw [ite_eq_right hi]
        apply Finset.sum_eq_zero
        intro l hl
        apply ite_eq_right
        intro he
        apply hi
        exact show (j : ℕ) < (date i : ℕ) from he.symm ▸ (Finset.mem_Ioo.mp hl).1

end IsotropicDrift.Foundations.Clearing
