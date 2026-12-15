/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation

/-!
# Skew matrices are closed under `finsum`
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem isSkew_zero : IsSkew (0 : PDE.Mat d) := by
  simp [IsSkew]

theorem isSkew_add {M N : PDE.Mat d} (hM : IsSkew M) (hN : IsSkew N) : IsSkew (M + N) := by
  unfold IsSkew at *
  rw [Matrix.transpose_add, hM, hN, neg_add]

theorem isSkew_smul {M : PDE.Mat d} (c : ℝ) (hM : IsSkew M) : IsSkew (c • M) := by
  unfold IsSkew at *
  rw [Matrix.transpose_smul, hM, smul_neg]

theorem isSkew_finsum_mem {ι : Type*} (I : Set ι) (M : ι → PDE.Mat d)
    (h : ∀ i ∈ I, IsSkew (M i)) : IsSkew (∑ᶠ i ∈ I, M i) := by
  classical
  rw [finsum_mem_def]
  unfold IsSkew
  by_cases hf : (Function.support (I.indicator M)).Finite
  · have h1 := map_finsum (Matrix.transposeAddEquiv (Fin d) (Fin d) ℝ) hf
    simp only [Matrix.transposeAddEquiv_apply] at h1
    rw [h1, ← finsum_neg_distrib]
    refine finsum_congr fun i => ?_
    by_cases hi : i ∈ I
    · rw [Set.indicator_of_mem hi]; exact h i hi
    · simp [Set.indicator_of_notMem hi]
  · rw [finsum_of_infinite_support hf]
    simp

end IsotropicDrift.Construction

end
