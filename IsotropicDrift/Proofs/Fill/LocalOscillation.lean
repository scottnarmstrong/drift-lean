/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.ScalarInterval
public import IsotropicDrift.Proofs.Fill.SupportPropagation

/-!
# Local interval propagation through earlier generations

To bound the input to the step at a given label, one traces its
annular averages back through the earlier generations. The sum of
the greatest earlier radii bounds the expansion of the reading region.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem fillBall_subset_inflated_of_meets
    {z c : Vec d} {r R s : ℝ} (hr : 2 * r ≤ s)
    (hMeet : (eBall z r ∩ eBall c R).Nonempty) :
    eBall z r ⊆ eBall c (R + s) := by
  obtain ⟨y, hyz, hyc⟩ := hMeet
  intro x hx
  have hxy : vecEuclideanNorm (x - y) ≤ vecEuclideanNorm (x - z) + vecEuclideanNorm (y - z) := by
    rw [show x - y = (x - z) + (z - y) by abel]
    exact (vecEuclideanNorm_add_le _ _).trans_eq
      (congrArg _ (vecEuclideanNorm_sub_comm z y))
  have hxc : vecEuclideanNorm (x - c) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - c) := by
    rw [show x - c = (x - y) + (y - c) by abel]
    exact vecEuclideanNorm_add_le _ _
  change vecEuclideanNorm (x - c) < R + s
  change vecEuclideanNorm (x - z) < r at hx
  change vecEuclideanNorm (y - z) < r at hyz
  change vecEuclideanNorm (y - c) < R at hyc
  linarith only [hr, hx, hxy, hyz, hyc, hxc]

/-- If the initial input is interval-valued on the inflated reading ball,
the iterate immediately before the chosen label's generation retains that
interval on its entire sampling ball. -/
theorem fillScalarThrough_local_interval
    (I : Finset (Label d)) (a : Label d → NNReal) {p : ℝ} (hp : 0 ≤ p)
    (ξ : Label d → Vec d → ℝ) (A : Label d → Set (Vec d))
    (hA : ∀ β ∈ I, A β ⊆ eBall β.center (p * a β) ∧ 0 < volume (A β) ∧ volume (A β) ≠ ∞)
    (hRange : ∀ β ∈ I, ∀ x, ξ β x ∈ Icc (0 : ℝ) 1)
    (hZero : ∀ β ∈ I, ∀ x ∉ eBall β.center (p * a β), ξ β x = 0)
    (hDisjoint : ∀ β ∈ I, ∀ γ ∈ I, β ≠ γ → β.generation = γ.generation →
      Disjoint (eBall β.center (p * a β)) (eBall γ.center (p * a γ)))
    (w : Vec d → ℝ) {lo hi : ℝ}
    (hInt : ∀ j, ∀ β ∈ I, IntegrableOn (fillScalarThrough I ξ (fun γ u => integralAverage (A γ) u) j w) (A β))
    (c : Vec d) (R : ℝ) (N : ℕ)
    (hIn : ∀ᵐ x ∂volumeOn (eBall c (R + 2 * p * fillRadiusSum I a N)), w x ∈ Icc lo hi) :
    ∀ᵐ x ∂volumeOn (eBall c R),
      fillScalarThrough I ξ (fun γ u => integralAverage (A γ) u) N w x ∈ Icc lo hi := by
  let B := fun β => eBall β.center (p * a β)
  let step := fun β u => fillScalarStep (ξ β) (integralAverage (A β) u) u
  let M := fun j => fillRadiusSum I a j
  let V := fun j => eBall c (R + 2 * p * (M N - M j))
  have hoff (β : Label d) (hβ : β ∈ I) (u : Vec d → ℝ) (x : Vec d) (hx : x ∉ B β) :
      step β u x = u x := fillScalarStep_eq_of_cutoff_eq_zero (hZero β hβ x hx)
  have hRun (j : ℕ) : ∀ᵐ x ∂volumeOn (V j), fillThrough I step j w x ∈ Icc lo hi := by
    induction j with
    | zero =>
      have he : V 0 = eBall c (R + 2 * p * M N) := by
        simp only [V, M, fillRadiusSum, Finset.range_zero, Finset.sum_empty, sub_zero]
      rwa [he]
    | succ j ih =>
      let R' := R + 2 * p * (M N - M (j + 1))
      let δ := 2 * p * (fillMaxRadius I a j : ℝ)
      have hR : R' + δ = R + 2 * p * (M N - M j) := by
        dsimp only [R', δ, M]
        have hsum : fillRadiusSum I a (j + 1) = fillRadiusSum I a j + fillMaxRadius I a j :=
          Finset.sum_range_succ _ _
        rw [hsum]
        ring
      have hsub : V (j + 1) ⊆ V j := by
        intro x hx
        change vecEuclideanNorm (x - c) < R' at hx
        change vecEuclideanNorm (x - c) < _
        rw [← hR]
        exact hx.trans_le (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hp)
          (fillMaxRadius I a j).coe_nonneg))
      have ho : IsOpen (V (j + 1)) :=
        isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
      let u := fillThrough I step j w
      filter_upwards [ae_restrict_mem ho.measurableSet, ae_restrict_of_ae_restrict_of_subset hsub ih]
        with x hx hxu
      change fillGeneration I step j u x ∈ Icc lo hi
      by_cases hSome : ∃ β ∈ I, β.generation = j ∧ x ∈ B β
      · obtain ⟨β, hβ, hj, hxβ⟩ := hSome
        rw [← hj, fillGeneration_eq_step_on_sample I step B hoff hDisjoint u β hβ hxβ]
        have hB : B β ⊆ V j := by
          have hm := le_fillMaxRadius I a hβ
          rw [hj] at hm
          change eBall β.center (p * a β) ⊆ eBall c _
          rw [← hR]
          exact fillBall_subset_inflated_of_meets (by
            change 2 * (p * (a β : ℝ)) ≤ 2 * p * (fillMaxRadius I a j : ℝ)
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) hp)) ⟨x, hxβ, hx⟩
        have hMean := fillAverage_mem_Icc (hA β hβ).2.1 (hA β hβ).2.2 (hInt j β hβ)
          (ae_restrict_of_ae_restrict_of_subset ((hA β hβ).1.trans hB) ih)
        exact fillScalarStep_mem_Icc (hRange β hβ x).1 (hRange β hβ x).2 hxu hMean
      · rw [fillGeneration_eq_self_off_samples I step B hoff j u x
          (fun β hβ hj hmem => hSome ⟨β, hβ, hj, hmem⟩)]
        exact hxu
  have he : V N = eBall c R := by simp only [V, sub_self, mul_zero, add_zero]
  have h := hRun N
  rwa [he] at h

end IsotropicDrift.Construction

end
