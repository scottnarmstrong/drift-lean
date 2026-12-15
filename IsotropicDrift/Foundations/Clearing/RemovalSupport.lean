/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Basic.NNReal.Basic
import Mathlib.Topology.Compactness.Compact

/-! # Support propagation in clearing -/

public section

open Set
open scoped NNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE

variable {d : ℕ} {ι : Type*}

/-- The sets `S_j` in Section 8, indexed by the number
of generations completed. The seed is `S_k`; after `n` generations the
set is `S_{k-n}`. Only depths at most `k-9` are used in clearing. -/
@[expose] def removalSupport (p : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ)
    (k : ℕ) (seed : Set (Vec d)) : ℕ → Set (Vec d)
  | 0 => seed
  | n + 1 =>
    let S := removalSupport p ρ j k seed n
    S ∪ ⋃ i : {i // j i = k - (n + 1) ∧
        (euclideanClosedBall (p i) (2 * ρ i) ∩ S).Nonempty},
      euclideanClosedBall (p i.val) (2 * ρ i.val)

/-- The labels processed at depth `n`, Section 8. -/
@[expose] def removalProcessedAt (p : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ)
    (k : ℕ) (seed : Set (Vec d)) (n : ℕ) : Set ι :=
  {i | j i = k - (n + 1) ∧
    (euclideanClosedBall (p i) (2 * ρ i) ∩ removalSupport p ρ j k seed n).Nonempty}

/-- The maximum processed radius in the next generation, with empty maximum
zero, as in Section 8. -/
@[expose] noncomputable def removalMaxRadius [Fintype ι] (p : ι → Vec d) (ρ : ι → ℝ)
    (j : ι → ℕ) (k : ℕ) (seed : Set (Vec d)) (n : ℕ) : ℝ≥0 := by
  classical
  exact Finset.univ.sup (fun i => if i ∈ removalProcessedAt p ρ j k seed n then (ρ i).toNNReal else 0)

/-- The finite support recursion preserves compactness. -/
theorem isCompact_removalSupport [Finite ι] (p : ι → Vec d) (ρ : ι → ℝ)
    (j : ι → ℕ) (k : ℕ) {seed : Set (Vec d)} (hseed : IsCompact seed)
    (hρ : ∀ i, 0 < ρ i) (n : ℕ) :
    IsCompact (removalSupport p ρ j k seed n) := by
  induction n with
  | zero => exact hseed
  | succ n ih =>
    rw [removalSupport]
    refine ih.union (isCompact_iUnion ?_)
    intro i
    exact isCompact_euclideanClosedBall (p i.val) (mul_nonneg (by norm_num) (hρ i.val).le)

/-- The support bound of Section 8. Every point in the
propagated set has an explicit seed point within the sum of the diameters
of the processed doubles, with one maximal diameter per generation. -/
theorem exists_mem_seed_of_mem_removalSupport [Fintype ι] (p : ι → Vec d)
    (ρ : ι → ℝ) (j : ι → ℕ) (k : ℕ) (seed : Set (Vec d)) (hρ : ∀ i, 0 < ρ i)
    (n : ℕ) {x : Vec d} (hx : x ∈ removalSupport p ρ j k seed n) :
    ∃ y ∈ seed, vecEuclideanNorm (x - y) ≤
      4 * ∑ l ∈ Finset.range n, (removalMaxRadius p ρ j k seed l : ℝ) := by
  classical
  induction n generalizing x with
  | zero =>
    refine ⟨x, hx, ?_⟩
    simp [vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0)]
  | succ n ih =>
    let M l : ℝ := removalMaxRadius p ρ j k seed l
    rw [removalSupport] at hx
    change ∃ y ∈ seed, vecEuclideanNorm (x - y) ≤ 4 * ∑ l ∈ Finset.range (n + 1), M l
    rw [Finset.sum_range_succ, mul_add]
    rcases hx with hx | hx
    · obtain ⟨y, hy, hdist⟩ := ih hx
      exact ⟨y, hy, hdist.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (NNReal.coe_nonneg _)))⟩
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      obtain ⟨z, hzi, hz⟩ := i.property.2
      obtain ⟨y, hy, hdist⟩ := ih hz
      have hi : (i : ι) ∈ removalProcessedAt p ρ j k seed n := i.property
      have hM : ρ i.val ≤ M n := by
        have hm := Finset.le_sup (s := Finset.univ)
          (f := fun i => if i ∈ removalProcessedAt p ρ j k seed n then (ρ i).toNNReal else 0)
          (Finset.mem_univ i.val)
        rw [ite_eq_left hi] at hm
        exact (Real.toNNReal_le_iff_le_coe).mp hm
      have hr : 0 ≤ 2 * ρ i.val := mul_nonneg (by norm_num) (hρ i.val).le
      have hxR := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).mp hxi
      have hzR := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).mp hzi
      have hdistxz : vecEuclideanNorm (x - z) ≤ 4 * M n := by
        rw [show x - z = (x - p i.val) + -(z - p i.val) by abel]
        refine (vecEuclideanNorm_add_le _ _).trans ?_
        rw [vecEuclideanNorm_neg]
        linarith only [hxR, hzR, hM]
      refine ⟨y, hy, ?_⟩
      rw [show x - y = (x - z) + (z - y) by abel]
      refine (vecEuclideanNorm_add_le _ _).trans ?_
      change vecEuclideanNorm (z - y) ≤ 4 * ∑ l ∈ Finset.range n, M l at hdist
      linarith only [hdistxz, hdist]

end IsotropicDrift.Foundations.Clearing
