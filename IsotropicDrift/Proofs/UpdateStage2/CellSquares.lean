/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateCompetitor.Remainder
import Mathlib.Algebra.Order.Chebyshev

/-!
# Square sums over overlapping cells (Section 11)

`cell_sq_pointwise`: for `T = Σ_k ξ_k` with `|ξ_k| ≤ c θ_k`, `ξ_k = 0` off `Q_k` and at most `M` of the
sets `Q_k` containing `y`, `|T(y)|² ≤ M c² Σ_k 1_{Q_k}(y) θ_k(y)²` (Cauchy–Schwarz).
`cell_sq_integral`: its integral over any set is at most `M c² Σ_k ∫_{Q_k} θ_k²`.
This is the square-sum over the cells `W` in the estimate of `Σ_W (π_W - π_W(x_i)) ∇u_W` and of
`Σ_W t_W ∇π_W`.
-/

public section

open Set MeasureTheory PDE

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ} {ι : Type*}

open scoped Classical in
/-- Cauchy–Schwarz for a cell sum `Σ_k ξ_k` with `|ξ_k| ≤ c θ_k` and `ξ_k = 0` off `Q_k`, at one
point lying in at most `M` of the sets `Q_k`. -/
theorem cell_sq_pointwise (K : Finset ι) (Q : ι → Set (Vec d)) (ξ : ι → Vec d)
    (θ : ι → ℝ) {c : ℝ} {M : ℕ} {y : Vec d}
    (hcount : (K.filter fun k => y ∈ Q k).card ≤ M)
    (hξ0 : ∀ k ∈ K, y ∉ Q k → ξ k = 0) (hξ : ∀ k ∈ K, vecEuclideanNorm (ξ k) ≤ c * |θ k|) :
    vecNormSq (∑ k ∈ K, ξ k) ≤ M * c ^ 2 * ∑ k ∈ K, (Q k).indicator (fun _ => θ k ^ 2) y := by
  set N := K.filter fun k => y ∈ Q k with hN
  have hsum : ∑ k ∈ K, ξ k = ∑ k ∈ N, ξ k := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkN => ?_).symm
    exact hξ0 k hk fun h => hkN (Finset.mem_filter.mpr ⟨hk, h⟩)
  have hind : ∑ k ∈ K, (Q k).indicator (fun _ => θ k ^ 2) y = ∑ k ∈ N, θ k ^ 2 := by
    rw [hN, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : y ∈ Q k <;> simp [h]
  rw [hsum, hind]
  have h1 : vecEuclideanNorm (∑ k ∈ N, ξ k) ≤ ∑ k ∈ N, c * |θ k| :=
    (UpdateCompetitor.cmp_norm_sum_le N _).trans (Finset.sum_le_sum fun k hk =>
      hξ k (Finset.mem_filter.mp hk).1)
  have h2 : (∑ k ∈ N, c * |θ k|) ^ 2 ≤ N.card * ∑ k ∈ N, (c * |θ k|) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : vecNormSq (∑ k ∈ N, ξ k) = vecEuclideanNorm (∑ k ∈ N, ξ k) ^ 2 := by
    rw [vecEuclideanNorm, Real.sq_sqrt (vecNormSq_nonneg _)]
  rw [h3]
  refine (pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) h1 2).trans (h2.trans ?_)
  have hcard : (N.card : ℝ) ≤ M := by exact_mod_cast hcount
  have h5 : ∑ k ∈ N, (c * |θ k|) ^ 2 = c ^ 2 * ∑ k ∈ N, θ k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, sq_abs]
  rw [h5]
  have h6 : 0 ≤ c ^ 2 * ∑ k ∈ N, θ k ^ 2 :=
    mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  calc (N.card : ℝ) * (c ^ 2 * ∑ k ∈ N, θ k ^ 2)
      ≤ M * (c ^ 2 * ∑ k ∈ N, θ k ^ 2) := mul_le_mul_of_nonneg_right hcard h6
    _ = M * c ^ 2 * ∑ k ∈ N, θ k ^ 2 := by ring

/-- The integral of the right side of `cell_sq_pointwise` over `A`. -/
theorem cell_sq_integral (K : Finset ι) (Q : ι → Set (Vec d)) (θ : ι → Vec d → ℝ)
    (hQ : ∀ k ∈ K, MeasurableSet (Q k))
    (hY : ∀ k ∈ K, IntegrableOn (fun y => θ k y ^ 2) (Q k)) (A : Set (Vec d)) {c : ℝ}
    {M : ℕ} :
    IntegrableOn (fun y => M * c ^ 2 * ∑ k ∈ K, (Q k).indicator (fun y => θ k y ^ 2) y) A ∧
    ∫ y in A, M * c ^ 2 * ∑ k ∈ K, (Q k).indicator (fun y => θ k y ^ 2) y ≤
      M * c ^ 2 * ∑ k ∈ K, ∫ y in Q k, θ k y ^ 2 := by
  have hi : ∀ k ∈ K, Integrable ((Q k).indicator (fun y => θ k y ^ 2)) volume :=
    fun k hk => (integrable_indicator_iff (hQ k hk)).mpr (hY k hk)
  refine ⟨((integrable_finsetSum K hi).const_mul _).integrableOn, ?_⟩
  have hM : 0 ≤ (M : ℝ) * c ^ 2 := by positivity
  rw [integral_const_mul, integral_finsetSum K fun k hk => (hi k hk).integrableOn]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) hM
  rw [setIntegral_indicator (hQ k hk)]
  exact setIntegral_mono_set (hY k hk) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall inter_subset_right)

end IsotropicDrift.UpdateStage2

end
