/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.AnnularExpansion
import PDEFoundation.Measure.VectorForcingZeroExtension
import PDEFoundation.Sobolev.Trace.Extension.ExtBound

/-! # Pointwise majorants for the descending removal sum -/

public section

open Set

namespace IsotropicDrift.Foundations.Clearing

open PDE

variable {d N : ℕ} {ι : Type*} [Fintype ι]

private theorem norm_smul_le_of_abs_le_one (v : Vec d) {c : ℝ} (hc : |c| ≤ 1) :
    vecEuclideanNorm (c • v) ≤ vecEuclideanNorm v := by
  rw [vecEuclideanNorm_smul]
  exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) hc

private theorem norm_weighted_sum_le (P : ℕ → ℝ) (date : ι → Fin N) (h : ι → Vec d → Vec d)
    (j : Fin N) (x : Vec d) (hP : ∀ n, |P n| ≤ 1) :
    vecEuclideanNorm (∑ i ∈ Finset.univ.filter (fun i => j < date i), P (date i) • h i x) ≤
      ∑ i ∈ Finset.univ.filter (fun i => j < date i), vecEuclideanNorm (h i x) := by
  classical
  apply (TraceLane.ext_vecEuclideanNorm_sum_le _ _).trans
  exact Finset.sum_le_sum fun i _ => norm_smul_le_of_abs_le_one _ (hP (date i))

/-- The pointwise bound by `Z` on each processed double, as in
Section 8. -/
theorem removal_incoming_norm_le (date : ι → Fin N) (B : ι → Set (Vec d)) (ζ : ι → Vec d → ℝ)
    (hdis : ∀ i l, i ≠ l → date i = date l → Disjoint (B i) (B l))
    (hζ : ∀ i x, ζ i x ∈ Icc (0 : ℝ) 1) (hzero : ∀ i x, x ∉ B i → ζ i x = 0)
    (G₀ : Vec d → Vec d) (h : ι → Vec d → Vec d)
    (i : ι) (x : Vec d) (hx : x ∈ B i) :
    let U k := ⋃ i : {i // (date i : ℕ) = k}, B i.val
    let L i := ⋃ k : {k // k < (date i : ℕ)}, U k.val
    vecEuclideanNorm (incomingCurrent (fun l => (date l).val) ζ G₀ h (date i) N x) ≤
      (⋃ k, U k).indicator (fun x => vecEuclideanNorm (G₀ x)) x +
        ∑ l, (L l).indicator (fun _ => (1 : ℝ)) x * vecEuclideanNorm (h l x) := by
  classical
  let θ := generationCutoff (fun i => (date i).val) ζ
  let P l := interveningCutoff θ (date i) l x
  let U (k : ℕ) := ⋃ i : {i // (date i : ℕ) = k}, B i.val
  let L i := ⋃ k : {k // k < (date i : ℕ)}, U k.val
  let s := Finset.univ.filter (fun l => date i < date l)
  have hθ := generationCutoff_mem_Icc (fun i => (date i).val) B ζ
    (fun i l hn he => hdis i l hn (Fin.ext he)) hζ hzero
  have hP (l : ℕ) : |P l| ≤ 1 := by
    obtain ⟨ha, hb⟩ := interveningCutoff_mem_Icc hθ (date i) l x
    exact (abs_of_nonneg ha).trans_le hb
  have hUi : x ∈ U (date i) := mem_iUnion.mpr ⟨⟨i, rfl⟩, hx⟩
  have hUx : x ∈ ⋃ k, U k := mem_iUnion.mpr ⟨date i, hUi⟩
  have hL (l : ι) (hl : l ∈ s) : x ∈ L l :=
    mem_iUnion.mpr ⟨⟨date i, (Finset.mem_filter.mp hl).2⟩, hUi⟩
  change vecEuclideanNorm (incomingCurrent (fun l => (date l).val) ζ G₀ h (date i) N x) ≤
    (⋃ k, U k).indicator (fun x => vecEuclideanNorm (G₀ x)) x +
      ∑ l, (L l).indicator (fun _ => (1 : ℝ)) x * vecEuclideanNorm (h l x)
  rw [incomingCurrent_eq_sum_older, indicator_of_mem hUx]
  refine (vecEuclideanNorm_add_le _ _).trans (add_le_add
    (norm_smul_le_of_abs_le_one _ (hP N)) ((norm_weighted_sum_le P date h (date i) x hP).trans ?_))
  calc
    _ = ∑ l ∈ s, (L l).indicator (fun _ => (1 : ℝ)) x * vecEuclideanNorm (h l x) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [indicator_of_mem (hL l hl), one_mul]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ =>
      mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x) (vecEuclideanNorm_nonneg _))

/-- The final pointwise bound in Section 8. It also
holds at intermediate dates for the same union of processed doubles. -/
theorem removal_difference_norm_le (date : ι → Fin N) (B : ι → Set (Vec d)) (ζ : ι → Vec d → ℝ)
    (hdis : ∀ i l, i ≠ l → date i = date l → Disjoint (B i) (B l))
    (hζ : ∀ i x, ζ i x ∈ Icc (0 : ℝ) 1) (hzero : ∀ i x, x ∉ B i → ζ i x = 0)
    (G₀ : Vec d → Vec d) (h : ι → Vec d → Vec d)
    (hh : ∀ i, Function.support (h i) ⊆ B i) (j : Fin N) (x : Vec d) :
    vecEuclideanNorm (incomingCurrent (fun l => (date l).val) ζ G₀ h j N x - G₀ x) ≤
      (⋃ i, B i).indicator (fun x => vecEuclideanNorm (G₀ x)) x +
        ∑ i, vecEuclideanNorm (h i x) := by
  classical
  let θ := generationCutoff (fun i => (date i).val) ζ
  let P l := interveningCutoff θ j l x
  have hθ := generationCutoff_mem_Icc (fun i => (date i).val) B ζ
    (fun i l hn he => hdis i l hn (Fin.ext he)) hζ hzero
  have hP (l : ℕ) : |P l| ≤ 1 := by
    obtain ⟨ha, hb⟩ := interveningCutoff_mem_Icc hθ j l x
    exact (abs_of_nonneg ha).trans_le hb
  by_cases hx : x ∈ ⋃ i, B i
  · rw [incomingCurrent_eq_sum_older, indicator_of_mem hx]
    have hdiff : |P N - 1| ≤ 1 := by
      obtain ⟨ha, hb⟩ := interveningCutoff_mem_Icc hθ j N x
      rw [abs_of_nonpos (sub_nonpos.mpr hb)]
      linarith only [ha]
    have he :
        P N • G₀ x + (∑ i ∈ Finset.univ.filter (fun i => j < date i), P (date i) • h i x) - G₀ x =
          (P N - 1) • G₀ x + ∑ i ∈ Finset.univ.filter (fun i => j < date i), P (date i) • h i x := by
      rw [sub_smul, one_smul]
      abel
    rw [he]
    refine (vecEuclideanNorm_add_le _ _).trans (add_le_add
      (norm_smul_le_of_abs_le_one _ hdiff) ((norm_weighted_sum_le P date h j x hP).trans ?_))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => vecEuclideanNorm_nonneg _)
  · have hxB (i : ι) : x ∉ B i := fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩)
    have hEq := incomingCurrent_eq_seed_of_vanishing (fun l => (date l).val) ζ G₀ h
      (fun i => hzero i x (hxB i)) (fun i => Function.notMem_support.mp (fun hs => hxB i (hh i hs))) j N
    rw [hEq, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact add_nonneg (indicator_nonneg (fun y _ => vecEuclideanNorm_nonneg (G₀ y)) x)
      (Finset.sum_nonneg (fun i _ => vecEuclideanNorm_nonneg (h i x)))

end IsotropicDrift.Foundations.Clearing
