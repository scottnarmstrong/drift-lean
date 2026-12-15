/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Proofs.UpdateStage3.TwoRegion
import IsotropicDrift.Proofs.UpdateCompetitor.Remainder
import Mathlib.Algebra.Order.Chebyshev

/-!
# Stage 3: the `L²` norm of `Σ_W t_W ∇π_W` (Section 11)

At most `m` of the fields `t_W ∇π_W` are nonzero at a point (finite overlap of the cubes `W'`), so
`|Σ_W t_W ∇π_W|² ≤ m (C₁/H)² Σ_W t_W² 1_{W'}`.
-/

public section

open MeasureTheory Set PDE
open scoped Classical
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- `|Σ w_k|² ≤ m Σ |w_k|²` when at most `m` of the `w_k` are nonzero. -/
theorem stage3_normSq_sum_le {ι : Type*} (s : Finset ι) (w : ι → Vec d) {m : ℕ}
    (hm : (s.filter fun k => w k ≠ 0).card ≤ m) :
    vecNormSq (∑ k ∈ s, w k) ≤ m * ∑ k ∈ s, vecNormSq (w k) := by
  set N := s.filter fun k => w k ≠ 0 with hN
  have hsum : ∑ k ∈ s, w k = ∑ k ∈ N, w k := by
    rw [hN, Finset.sum_filter_ne_zero]
  have hsq : ∑ k ∈ s, vecNormSq (w k) = ∑ k ∈ N, vecNormSq (w k) := by
    rw [hN]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkN => ?_).symm
    have : w k = 0 := by
      by_contra h
      exact hkN (Finset.mem_filter.mpr ⟨hk, h⟩)
    rw [this]
    unfold vecNormSq vecDot
    simp
  have hnorm : ∀ x : Vec d, vecNormSq x = vecEuclideanNorm x ^ 2 := fun x => by
    unfold vecEuclideanNorm; exact (Real.sq_sqrt (vecNormSq_nonneg _)).symm
  rw [hsum, hsq, hnorm]
  simp only [hnorm]
  have h1 := UpdateCompetitor.cmp_norm_sum_le N w
  have h2 : vecEuclideanNorm (∑ k ∈ N, w k) ^ 2 ≤ (∑ k ∈ N, vecEuclideanNorm (w k)) ^ 2 :=
    pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) h1 2
  refine h2.trans ?_
  refine (sq_sum_le_card_mul_sum_sq (s := N) (f := fun k => vecEuclideanNorm (w k))).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm)
    (Finset.sum_nonneg fun k _ => sq_nonneg _)

/-- **The `L²` bound of `Σ_W t_W ∇π_W`.** -/
theorem stage3_cellfield_l2 {ι : Type*} (s : Finset ι) {S : Set (Vec d)}
    {H C1 : ℝ} (xW : ι → Vec d) (t : ι → Vec d → ℝ)
    (dφ : ι → Vec d → Vec d)
    (hsupp : ∀ k ∈ s, ∀ x, x ∉ cube (xW k) (7 / 4 * H) → dφ k x = 0)
    (hb : ∀ k ∈ s, ∀ x, vecEuclideanNorm (dφ k x) ≤ C1 / H)
    (hW'm : ∀ k ∈ s, MeasurableSet (cube (xW k) (7 / 4 * H)))
    (ht : ∀ k ∈ s, IntegrableOn (fun x => t k x ^ 2) (cube (xW k) (7 / 4 * H)))
    {m : ℕ} (hm : ∀ y, (s.filter fun k => y ∈ cube (xW k) (7 / 4 * H)).card ≤ m)
    (hint : IntegrableOn (fun x => vecNormSq (∑ k ∈ s, t k x • dφ k x)) S) :
    ∫ x in S, vecNormSq (∑ k ∈ s, t k x • dφ k x) ≤
      m * (C1 / H) ^ 2 * ∑ k ∈ s, ∫ x in cube (xW k) (7 / 4 * H), t k x ^ 2 := by
  set B : Vec d → ℝ := fun x => m * (C1 / H) ^ 2 *
    ∑ k ∈ s, (cube (xW k) (7 / 4 * H)).indicator (fun y => t k y ^ 2) x with hB
  have hBi : Integrable B := by
    refine ((integrable_finsetSum _ fun k hk => ?_).const_mul _)
    exact (integrable_indicator_iff (hW'm k hk)).mpr (ht k hk)
  have hB0 : ∀ x, 0 ≤ B x := fun x => by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
    exact indicator_nonneg (fun y _ => sq_nonneg _) x
  have hpt : ∀ x, vecNormSq (∑ k ∈ s, t k x • dφ k x) ≤ B x := by
    intro x
    have hcard : (s.filter fun k => t k x • dφ k x ≠ 0).card ≤ m := by
      refine le_trans (Finset.card_le_card fun k hk => ?_) (hm x)
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, ?_⟩
      by_contra hx
      exact hk.2 (by rw [hsupp k hk.1 x hx, smul_zero])
    refine (stage3_normSq_sum_le s _ hcard).trans ?_
    rw [hB]
    simp only
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    by_cases hx : x ∈ cube (xW k) (7 / 4 * H)
    · rw [indicator_of_mem hx, vecNormSq_smul]
      have h1 : vecNormSq (dφ k x) ≤ (C1 / H) ^ 2 := by
        have := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hb k hk x) 2
        unfold vecEuclideanNorm at this
        rwa [Real.sq_sqrt (vecNormSq_nonneg _)] at this
      nlinarith only [h1, sq_nonneg (t k x), vecNormSq_nonneg (dφ k x)]
    · rw [indicator_of_notMem hx, hsupp k hk x hx, smul_zero]
      unfold vecNormSq vecDot
      simp
  calc ∫ x in S, vecNormSq (∑ k ∈ s, t k x • dφ k x) ≤ ∫ x in S, B x :=
        integral_mono hint hBi.integrableOn hpt
    _ ≤ ∫ x, B x := setIntegral_le_integral hBi (ae_of_all _ hB0)
    _ = _ := by
        rw [hB, integral_const_mul, integral_finsetSum _ fun k hk =>
          (integrable_indicator_iff (hW'm k hk)).mpr (ht k hk)]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [integral_indicator (hW'm k hk)]

end IsotropicDrift.UpdateStage3
