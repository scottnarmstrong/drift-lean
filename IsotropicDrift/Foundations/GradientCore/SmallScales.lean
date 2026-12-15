/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unobstructed balls for the small-radius witnesses -/

public section

open PDE Set

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda

variable {d : ℕ}

private theorem meet_center_bound {z c : Vec d} {r a : ℝ}
    (h : (eBall c a ∩ eBall z (16 * r)).Nonempty) :
    vecEuclideanNorm (c - z) < a + 16 * r := by
  obtain ⟨x, hx, hx'⟩ := h
  have ht := norm_sub_triangle c x z
  rw [vecEuclideanNorm_sub_comm c x] at ht
  exact ht.trans_lt (add_lt_add (show vecEuclideanNorm (x - c) < a from hx)
    (show vecEuclideanNorm (x - z) < 16 * r from hx'))

/-- The two choices of radius in Section 8. The chosen
radius is common to all points in the region where the cutoff is below
u₀, and all the corresponding twice-enlarged balls see only obstacles of
radius at most ε times that radius. -/
theorem small_scale_unobstructed {ι : Type*} (I : Finset ι) (c : ι → Vec d)
    (a : ι → ℝ) (k : ι → ℕ) {z : Vec d} {r ε ρ g : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hg : 0 ≤ g) (hρ : 1 + 32 / ε ≤ ρ)
    (hcut : (obstacleCutoff I c a z : ℝ) < r)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, k i < k j → a i ≤ g * a j)
    (hsame : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → k i = k j →
      ρ * (a i + a j) ≤ vecEuclideanNorm (c i - c j)) :
    let t₀ := (1 / 50 : ℝ) * ε * r / 64
    let u₀ := t₀ / 10
    g * (1200 * r) ≤ ε * t₀ →
    ∃ s ∈ ({r, t₀} : Set ℝ), ∀ x ∈ eBall z r,
      (obstacleCutoff I c a x : ℝ) < u₀ →
      ∀ i ∈ I, (eBall (c i) (a i) ∩ eBall x (2 * s)).Nonempty → a i ≤ ε * s := by
  classical
  dsimp only
  intro hgap
  let t₀ := (1 / 50 : ℝ) * ε * r / 64
  have ht : 0 < t₀ := by dsimp [t₀]; positivity
  have htr : t₀ ≤ r := by
    dsimp only [t₀]
    linarith only [mul_le_mul_of_nonneg_right hε₁ hr.le, hr]
  have hsub {x : Vec d} (hx : x ∈ eBall z r) {s : ℝ} (hs : s ≤ r) :
      eBall x (2 * s) ⊆ eBall z (16 * r) := by
    have hx' : vecEuclideanNorm (x - z) < r := hx
    exact eBall_subset_of_norm_add_le (by linarith only [hx', hs, hr])
  by_cases hall : ∀ i ∈ I, (eBall (c i) (a i) ∩ eBall z (16 * r)).Nonempty → a i ≤ ε * r
  · refine ⟨r, by simp only [mem_insert_iff, true_or], ?_⟩
    intro x hx _ i hi hm
    exact hall i hi (hm.mono (inter_subset_inter_right _ (hsub hx le_rfl)))
  · push Not at hall
    obtain ⟨j, hj, hjmeet, hjbig⟩ := hall
    refine ⟨t₀, mem_insert_of_mem _ (mem_singleton _), ?_⟩
    intro x hx hxl i hi himeet
    have hiambient := himeet.mono (inter_subset_inter_right _ (hsub hx htr))
    have hii := obstacle_radius_lt I c a hcut hi hiambient
    have hjj := obstacle_radius_lt I c a hcut hj hjmeet
    have hib : a i ≤ 1200 * r := by linarith only [hii]
    have hjb : a j ≤ 1200 * r := by linarith only [hjj]
    have hεt : ε * t₀ ≤ ε * r := mul_le_mul_of_nonneg_left htr hε.le
    have hneq : i ≠ j := by
      intro he
      subst i
      have hxl' : (obstacleCutoff I c a x : ℝ) < t₀ := by
        change (obstacleCutoff I c a x : ℝ) < t₀ / 10 at hxl
        linarith only [hxl, ht]
      have hwide : eBall x (2 * t₀) ⊆ eBall x (16 * t₀) :=
        fun w hy => (show vecEuclideanNorm (w - x) < 2 * t₀ from hy).trans_le
          (show 2 * t₀ ≤ 16 * t₀ by linarith only [ht])
      have hlt := obstacle_radius_lt I c a hxl' hj
        (himeet.mono (inter_subset_inter_right _ hwide))
      have hgt : 64 * t₀ < (1 / 50 : ℝ) * a j := by
        dsimp only [t₀]
        linarith only [hjbig]
      linarith only [hlt, hgt, ht]
    rcases lt_trichotomy (k i) (k j) with hlow | heq | hhigh
    · exact (hcross i hi j hj hlow).trans ((mul_le_mul_of_nonneg_left hjb hg).trans hgap)
    · by_contra! hn
      have hci := meet_center_bound hiambient
      have hcj := meet_center_bound hjmeet
      have hsep := hsame i hi j hj hneq heq
      have htri := norm_sub_triangle (c i) z (c j)
      rw [vecEuclideanNorm_sub_comm z (c j)] at htri
      have hsum : ε * r ≤ a i + a j := by
        linarith only [hn, hjbig, mul_pos hε ht]
      have hbudget : 32 * r ≤ (32 / ε) * (a i + a j) := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hε).2
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa only [mul_comm r ε] using hsum) (by norm_num)
      have hsum₀ : 0 ≤ a i + a j := (mul_pos hε hr).le.trans hsum
      have hmin := mul_le_mul_of_nonneg_right hρ hsum₀
      rw [add_mul, one_mul] at hmin
      linarith only [hci, hcj, hsep, htri, hbudget, hmin]
    · have hh := (hcross j hj i hi hhigh).trans
        ((mul_le_mul_of_nonneg_left hib hg).trans (hgap.trans hεt))
      exact (not_le_of_gt hjbig hh).elim

end IsotropicDrift.Foundations.GradientCore

end
