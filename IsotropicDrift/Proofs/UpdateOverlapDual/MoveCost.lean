/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The cost of moving the pole

Section 11: replacing `x` by a nearby net point changes `Σ_W a_W(x)·Y_W` by at most
`(sup_W |∇_x a_W|) |x - x'| Σ_W |Y_W|`.
-/

public section

open scoped BigOperators

namespace IsotropicDrift.UpdateOverlapDual

open PDE

variable {d : ℕ} {ι : Type*}

/-- `|Σ_k (w_k - w'_k)·Y_k| ≤ ε Σ_{k ∈ T} Σ_j |Y_{k,j}|` when `|w_k - w'_k| ≤ ε` and the weights
vanish off the finite set `T`. -/
theorem finsum_vecDot_sub_le (T : Finset ι) (w w' Y : ι → Vec d) {ε : ℝ}
    (hw : ∀ k ∉ T, w k = 0) (hw' : ∀ k ∉ T, w' k = 0)
    (hε : ∀ k ∈ T, vecEuclideanNorm (w k - w' k) ≤ ε) :
    |(∑ᶠ k, vecDot (w k) (Y k)) - ∑ᶠ k, vecDot (w' k) (Y k)| ≤
      ε * ∑ k ∈ T, ∑ j, |Y k j| := by
  have hs : ∀ v : ι → Vec d, (∀ k ∉ T, v k = 0) →
      (∑ᶠ k, vecDot (v k) (Y k)) = ∑ k ∈ T, vecDot (v k) (Y k) := fun v hv =>
    finsum_eq_sum_of_support_subset _ fun k hk => by
      by_contra h
      exact hk (by simp [hv k h, vecDot])
  rw [hs w hw, hs w' hw', ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have e : vecDot (w k) (Y k) - vecDot (w' k) (Y k) = ∑ j, (w k - w' k) j * Y k j := by
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((abs_apply_le_vecEuclideanNorm _ j).trans (hε k hk)) (abs_nonneg _)

end IsotropicDrift.UpdateOverlapDual

end
