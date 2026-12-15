/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds

/-!
# Products and sums with at most one active term

If at most one index of a set `s` has a nonzero term (Section 11: one multiplier per generation
acts at each point), the `finprod` of `1 + f i` and the `finsum` of the skew terms are single terms.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ} {ι : Type*}

/-- Index with a nonzero term, if any: the other terms vanish. -/
private theorem eq_single_of_unique {s : Set ι} {f : ι → ℝ} (hu : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = 0 ∨ f j = 0)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (h0 : f i₀ ≠ 0) : ∀ j ∈ s, j ≠ i₀ → f j = 0 := by
  intro j hj hne
  exact (hu j hj i₀ hi₀ hne).resolve_right h0

/-- The product `∏ᶠ i ∈ s, (1 + f i)` is `1 + t` with `|t| ≤ e` if `|f i| ≤ e` and at most one
`f i` is nonzero. -/
theorem finprod_one_add_of_unique {s : Set ι} {f : ι → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hb : ∀ i ∈ s, |f i| ≤ e) (hu : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = 0 ∨ f j = 0) :
    ∃ t : ℝ, |t| ≤ e ∧ ∏ᶠ i ∈ s, (1 + f i) = 1 + t := by
  classical
  by_cases hall : ∀ i ∈ s, f i = 0
  · refine ⟨0, by simpa using he, ?_⟩
    rw [finprod_mem_eq_one_of_forall_eq_one]
    · simp
    · intro i hi; simp [hall i hi]
  · push Not at hall
    obtain ⟨i₀, hi₀, h0⟩ := hall
    refine ⟨f i₀, hb i₀ hi₀, ?_⟩
    rw [finprod_mem_def]
    rw [finprod_eq_single _ i₀]
    · simp [Set.mulIndicator_of_mem hi₀]
    · intro j hj
      by_cases hjs : j ∈ s
      · rw [Set.mulIndicator_of_mem hjs, eq_single_of_unique hu hi₀ h0 j hjs hj]; simp
      · exact Set.mulIndicator_of_notMem hjs _

/-- The sum `∑ᶠ i ∈ s, P i` of matrices of operator norm at most `e'`, at most one of them nonzero,
has operator norm at most `e'`. -/
theorem opNormLe_finsum_of_unique {s : Set ι} {P : ι → PDE.Mat d} {e : ℝ} (he : 0 ≤ e)
    (hb : ∀ i ∈ s, OpNormLe (P i) e) (hu : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i = 0 ∨ P j = 0) :
    OpNormLe (∑ᶠ i ∈ s, P i) e := by
  classical
  by_cases hall : ∀ i ∈ s, P i = 0
  · rw [finsum_mem_eq_zero_of_forall_eq_zero hall]
    intro ξ
    change PDE.vecEuclideanNorm ((0 : PDE.Mat d).mulVec ξ) ≤ _
    rw [Matrix.zero_mulVec]
    rw [show PDE.vecEuclideanNorm (0 : PDE.Vec d) = 0 from PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_nonneg he (PDE.vecEuclideanNorm_nonneg ξ)
  · push Not at hall
    obtain ⟨i₀, hi₀, h0⟩ := hall
    have hrest : ∀ j ∈ s, j ≠ i₀ → P j = 0 := fun j hj hne =>
      (hu j hj i₀ hi₀ hne).resolve_right h0
    rw [finsum_mem_def, finsum_eq_single _ i₀]
    · rw [Set.indicator_of_mem hi₀]; exact hb i₀ hi₀
    · intro j hj
      by_cases hjs : j ∈ s
      · rw [Set.indicator_of_mem hjs, hrest j hjs hj]
      · exact Set.indicator_of_notMem hjs _

end IsotropicDrift.Construction

end
