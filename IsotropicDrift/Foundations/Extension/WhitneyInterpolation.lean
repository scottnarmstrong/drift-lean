/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.WhitneyPartition
public import IsotropicDrift.Foundations.Extension.ExteriorLocal

/-!
# Quantitative interpolation of Whitney coefficients

Section 4 of an earlier version. The Lipschitz cost of interpolating on the
exterior near a cell is the largest difference of neighboring coefficients
divided by the side length.
-/

public section

open Set Metric PDE PDE.Gehring
open scoped NNReal

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {E : Set (Vec d)} (W : WhitneyCover E 4)

/-- Interpolation with the normalized Whitney weights. -/
@[expose] noncomputable def whitneyInterpolate (a : W.ι → ℝ) (x : Vec d) : ℝ :=
  tsum (fun i => whitneyWeight W i x * a i)

/-- If all active coefficients lie within a given distance of a constant,
their Whitney interpolant satisfies the same bound. -/
theorem abs_whitneyInterpolate_sub_le (hE : IsOpen E) (hne : Eᶜ.Nonempty) (a : W.ι → ℝ)
    {x : Vec d} (hx : x ∈ E) {b L : ℝ}
    (ha : ∀ i, dist x (W.center i) < W.side i → |a i - b| ≤ L) :
    |whitneyInterpolate W a x - b| ≤ L := by
  obtain ⟨S, _, _, hS⟩ := exists_finite_whitney_tents_near W hE hne hx
  have hδ := (hE.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hx)
  have hz (i : W.ι) (hi : i ∉ S) : whitneyWeight W i x = 0 := by
    rw [whitneyWeight, hS i hi x (mem_ball_self (half_pos hδ)), zero_div]
  have hw : ∑ j ∈ S, whitneyWeight W j x = 1 := by
    rw [← tsum_eq_sum (L := .unconditional _) hz]
    exact tsum_whitneyWeight W hE hne hx
  have hpos : 0 ≤ tsum (fun j => whitneyTent W j x) :=
    (show (0 : ℝ) ≤ 1 / 2 by norm_num).trans (half_le_tsum_whitneyTent W hE hne hx)
  rw [whitneyInterpolate, tsum_eq_sum (L := .unconditional _) (s := S)
    (fun j hj => by rw [hz j hj, zero_mul])]
  have he : (∑ j ∈ S, whitneyWeight W j x * a j) - b =
      ∑ j ∈ S, whitneyWeight W j x * (a j - b) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ S, whitneyWeight W j x * L := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : dist x (W.center j) < W.side j
      · have h := div_nonneg (whitneyTent_nonneg W j x) hpos
        rw [abs_mul, abs_of_nonneg (show 0 ≤ whitneyWeight W j x from h)]
        exact mul_le_mul_of_nonneg_left (ha j hj) h
      · rw [whitneyWeight, whitneyTent_eq_zero W j (not_lt.mp hj), zero_div, zero_mul,
          zero_mul, abs_zero]
    _ = L := by rw [← Finset.sum_mul, hw, one_mul]

/-- Interpolation near a Whitney cell has Lipschitz constant proportional
to the neighboring coefficient oscillation divided by the cell side. -/
theorem exists_lipschitzOnWith_whitneyInterpolate_near
    (hE : IsOpen E) (hne : Eᶜ.Nonempty) (a : W.ι → ℝ) {x : Vec d} (hx : x ∈ E)
    (i : W.ι) (hxi : dist x (W.center i) ≤ W.side i / 2)
    {L : ℝ} (hL : 0 ≤ L)
    (hcoeff : ∀ j, (closedBall (W.center i) (2 * W.side i) ∩
      closedBall (W.center j) (2 * W.side j)).Nonempty → |a j - a i| ≤ L) :
    ∃ r > 0, LipschitzOnWith
      (((2 + 4 * (57 : ℝ) ^ d) * (57 : ℝ) ^ d * L * 19 / W.side i).toNNReal)
      (whitneyInterpolate W a) (ball x r) := by
  classical
  obtain ⟨S, hcardS, hsideS, hS⟩ := exists_finite_whitney_tents_near W hE hne hx
  let s := W.side i
  let δ := infDist x Eᶜ
  let r := min (δ / 2) s
  let N := (57 : ℝ) ^ d
  have hs : 0 < s := W.side_pos i
  have hδ : 0 < δ := (hE.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hx)
  have hr : 0 < r := lt_min (half_pos hδ) hs
  have hδs : s ≤ δ := by
    have h := (whitney_depth_of_dist_center_le (by norm_num) W hne i hxi).1
    linarith
  let T := S.filter (fun j => (closedBall (W.center i) (2 * s) ∩
    closedBall (W.center j) (2 * W.side j)).Nonempty)
  have hTs : T ⊆ S := Finset.filter_subset _ _
  have hcard : (T.card : ℝ) ≤ N := (Nat.cast_le.mpr (Finset.card_le_card hTs)).trans hcardS
  have hnonneg : 0 ≤ N := by dsimp [N]; positivity
  have hsum (j : W.ι) (hj : j ∉ T) (y : Vec d) (hy : y ∈ ball x r) :
      whitneyTent W j y = 0 := by
    by_cases hjs : j ∈ S
    · apply whitneyTent_eq_zero W
      by_contra! hlt
      have hy' := mem_ball.mp hy
      have hiy : y ∈ closedBall (W.center i) (2 * s) := by
        rw [mem_closedBall]
        exact (dist_triangle y x (W.center i)).trans (by linarith [min_le_right (δ / 2) s])
      have hjy : y ∈ closedBall (W.center j) (2 * W.side j) := by
        rw [mem_closedBall]
        linarith [W.side_pos j]
      exact hj (Finset.mem_filter.mpr ⟨hjs, ⟨y, hiy, hjy⟩⟩)
    · exact hS j hjs y (ball_subset_ball (min_le_left _ _) hy)
  let m := fun y : Vec d => ∑ j ∈ T, whitneyTent W j y
  let f := fun y : Vec d => ∑ j ∈ T, whitneyTent W j y * (a j - a i)
  have hcoeffT (j : W.ι) (hj : j ∈ T) : |a j - a i| ≤ L :=
    hcoeff j (Finset.mem_filter.mp hj).2
  have hmass (y : Vec d) (hy : y ∈ ball x r) : 1 / 2 ≤ m y := by
    have hyE : y ∈ E := ball_infDist_compl_subset (ball_subset_ball
      (show r ≤ δ by linarith [min_le_left (δ / 2) s]) hy)
    have hh := half_le_tsum_whitneyTent W hE hne hyE
    rwa [tsum_eq_sum (L := .unconditional _) (s := T) (fun j hj => hsum j hj y hy)] at hh
  have hform (y : Vec d) (hy : y ∈ ball x r) :
      whitneyInterpolate W a y = a i + f y / m y := by
    have hden : tsum (fun j => whitneyTent W j y) = m y :=
      tsum_eq_sum (L := .unconditional _) (s := T) (fun j hj => hsum j hj y hy)
    have hneq : m y ≠ 0 := (half_pos (zero_lt_one : (0 : ℝ) < 1)).trans_le (hmass y hy) |>.ne'
    rw [whitneyInterpolate, tsum_eq_sum (L := .unconditional _) (s := T)
      (fun j hj => by rw [whitneyWeight, hsum j hj y hy, zero_div, zero_mul])]
    simp only [whitneyWeight, hden]
    have hrw (j : W.ι) : whitneyTent W j y / m y * a j = (whitneyTent W j y * a j) / m y := by ring
    simp only [hrw, ← Finset.sum_div]
    dsimp only [f, m] at *
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp
    ring
  let B := (19 : ℝ) / δ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht (j : W.ι) (hj : j ∈ T) (y z : Vec d) :
      |whitneyTent W j y - whitneyTent W j z| ≤ B * dist y z := by
    have hh := (lipschitzWith_whitneyTent W j).dist_le_mul y z
    rw [Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr (W.side_pos j).le)] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    dsimp only [B]
    rw [inv_eq_one_div]
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < δ / 19) (hsideS j (hTs hj))).trans_eq
      (by ring)
  have hmLip : LipschitzOnWith (N * B).toNNReal m (ball x r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y _ z _
    rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hnonneg hB)]
    dsimp only [m]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ T, B * dist y z := Finset.sum_le_sum fun j hj => ht j hj y z
      _ = (T.card : ℝ) * (B * dist y z) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hB dist_nonneg)
  have hfLip : LipschitzOnWith (N * B * L).toNNReal f (ball x r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y _ z _
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ N * B * L)]
    dsimp only [f]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ T, (B * dist y z) * L := by
        apply Finset.sum_le_sum
        intro j hj
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (ht j hj y z) (hcoeffT j hj) (abs_nonneg _) (mul_nonneg hB dist_nonneg)
      _ = (T.card : ℝ) * ((B * dist y z) * L) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hfb (y : Vec d) : |f y| ≤ N * L := by
    dsimp only [f]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ T, L := by
        apply Finset.sum_le_sum
        intro j hj
        have hTj : whitneyTent W j y ≤ 1 := max_le zero_le_one (by
          linarith [div_nonneg (dist_nonneg (x := y) (y := W.center j)) (W.side_pos j).le])
        rw [abs_mul, abs_of_nonneg (whitneyTent_nonneg W j y)]
        exact (mul_le_mul hTj (hcoeffT j hj) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = (T.card : ℝ) * L := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hL
  have hlip := lipschitzOnWith_div_of_bounds (m := (1 : ℝ) / 2) (M := N * L)
    (by norm_num) (mul_nonneg hnonneg hL) hfLip hmLip (fun y _ => hfb y) hmass
  refine ⟨r, hr, LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  have hdiv := hlip.dist_le_mul y hy z hz
  have hcoef : (((↑(N * B * L).toNNReal : ℝ) / (1 / 2) +
        (N * L) * ((N * B).toNNReal : ℝ) / (1 / 2) ^ 2).toNNReal : ℝ) =
      (2 + 4 * N) * N * B * L := by
    rw [Real.coe_toNNReal (N * B * L) (by positivity),
      Real.coe_toNNReal (N * B) (by positivity), Real.coe_toNNReal _ (by positivity)]
    ring
  rw [hcoef] at hdiv
  rw [hform y hy, hform z hz, Real.dist_eq, add_sub_add_left_eq_sub, ← Real.dist_eq]
  apply hdiv.trans
  have hcoef' : (2 + 4 * N) * N * B * L ≤
      (2 + 4 * N) * N * L * 19 / s := by
    dsimp only [B]
    have hb : 19 / δ ≤ 19 / s := div_le_div_of_nonneg_left (by norm_num) hs hδs
    calc
      _ = ((2 + 4 * N) * N * L) * (19 / δ) := by ring
      _ ≤ ((2 + 4 * N) * N * L) * (19 / s) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  rw [Real.coe_toNNReal _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (hcoef'.trans_eq (by ring)) dist_nonneg

end IsotropicDrift.Foundations.Extension
