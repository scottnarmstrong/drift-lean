/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import PDEFoundation.Ambient.EuclideanNorm

/-!
# `hdec`: the pointwise estimate on `E'`

`p.update`, Step 7 (Section 11). With `e.upd.final` and `e.upd.lin` the residual on `E'` is
`h_tot (f_{n_sub} + (χ_lin - 1) e_n + χ_lin ρ_n Δb_n) + Σ_g h_{>g} ℰ_g`. With `0 < h_tot ≤ 2`,
`|χ_lin - 1| ≤ B/4`, `ρ_n ≤ 2` and `0 ≤ h_{>g} ≤ 2` this gives the bound of `hdec`.
-/

public section

open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The norm of a finite sum is at most the sum of the norms. -/
theorem dec_vecNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Vec d) :
    vecEuclideanNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vecEuclideanNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (vecEuclideanNorm_eq_zero_iff.mpr rfl).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vecEuclideanNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- The algebra of the estimate: `‖e'‖ ≤ 2‖f_{n_sub}‖ + (B/2)‖e_n‖ + 8‖Δb‖ + 2 Σ_g ‖ℰ_g‖`. -/
theorem dec_pointwise_algebra {Hm a ρ B : ℝ} {F R Δ : Vec d} {m : ℕ} {c : ℕ → ℝ}
    {T : ℕ → Vec d} (hH0 : 0 < Hm) (hH : Hm ≤ 2) (ha : |a - 1| ≤ B / 4)
    (hB1 : B ≤ 1) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 2) (hc : ∀ g < m, 0 ≤ c g ∧ c g ≤ 2) :
    vecEuclideanNorm (Hm • (F + (a - 1) • R + (a * ρ) • Δ) + ∑ g ∈ Finset.range m, c g • T g) ≤
      2 * vecEuclideanNorm F + B / 2 * vecEuclideanNorm R + 8 * vecEuclideanNorm Δ +
        2 * ∑ g ∈ Finset.range m, vecEuclideanNorm (T g) := by
  have hF := vecEuclideanNorm_nonneg F
  have hR := vecEuclideanNorm_nonneg R
  have hΔ := vecEuclideanNorm_nonneg Δ
  have hT : ∀ g, 0 ≤ vecEuclideanNorm (T g) := fun g => vecEuclideanNorm_nonneg _
  have ha1 := abs_le.mp ha
  have h1 : vecEuclideanNorm (Hm • (F + (a - 1) • R + (a * ρ) • Δ)) ≤
      2 * vecEuclideanNorm F + B / 2 * vecEuclideanNorm R + 8 * vecEuclideanNorm Δ := by
    rw [vecEuclideanNorm_smul, abs_of_pos hH0]
    have h2 : vecEuclideanNorm (F + (a - 1) • R + (a * ρ) • Δ) ≤
        vecEuclideanNorm F + |a - 1| * vecEuclideanNorm R + |a * ρ| * vecEuclideanNorm Δ := by
      refine (vecEuclideanNorm_add_le _ _).trans ?_
      refine add_le_add ((vecEuclideanNorm_add_le _ _).trans ?_) ?_
      · rw [vecEuclideanNorm_smul]
      · rw [vecEuclideanNorm_smul]
    have h3 : |a * ρ| ≤ 5 / 2 := by
      rw [abs_mul, abs_of_nonneg hρ0]
      have : |a| ≤ 5 / 4 := by
        rw [abs_le]; constructor <;> linarith only [ha1.1, ha1.2, hB1]
      nlinarith only [this, hρ, hρ0, abs_nonneg a]
    have h4 : Hm * (vecEuclideanNorm F + |a - 1| * vecEuclideanNorm R + |a * ρ| * vecEuclideanNorm Δ) ≤
        2 * (vecEuclideanNorm F + B / 4 * vecEuclideanNorm R + 5 / 2 * vecEuclideanNorm Δ) := by
      refine mul_le_mul hH ?_ (by positivity) (by norm_num)
      have := mul_le_mul_of_nonneg_right ha hR
      have := mul_le_mul_of_nonneg_right h3 hΔ
      linarith only [this, ‹|a - 1| * vecEuclideanNorm R ≤ B / 4 * vecEuclideanNorm R›]
    calc Hm * vecEuclideanNorm (F + (a - 1) • R + (a * ρ) • Δ)
        ≤ Hm * (vecEuclideanNorm F + |a - 1| * vecEuclideanNorm R + |a * ρ| * vecEuclideanNorm Δ) :=
          mul_le_mul_of_nonneg_left h2 hH0.le
      _ ≤ 2 * (vecEuclideanNorm F + B / 4 * vecEuclideanNorm R + 5 / 2 * vecEuclideanNorm Δ) := h4
      _ ≤ _ := by linarith only [hΔ]
  have h5 : vecEuclideanNorm (∑ g ∈ Finset.range m, c g • T g) ≤
      2 * ∑ g ∈ Finset.range m, vecEuclideanNorm (T g) := by
    refine (dec_vecNorm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have hg' := hc g (Finset.mem_range.mp hg)
    rw [vecEuclideanNorm_smul, abs_of_nonneg hg'.1]
    exact mul_le_mul_of_nonneg_right hg'.2 (hT g)
  exact (vecEuclideanNorm_add_le _ _).trans (add_le_add h1 h5)

end IsotropicDrift.Construction

end
