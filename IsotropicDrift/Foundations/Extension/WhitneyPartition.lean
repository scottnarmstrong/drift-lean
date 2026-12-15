/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.WhitneyPacking

/-!
# A Lipschitz Whitney partition

Section 4 of an earlier version. Normalize dyadic tents on the exterior
Whitney cover. Their supports are locally finite, and each half-open
cell contributes at least one half to the normalizing sum.
-/

public section

open Set Metric PDE PDE.Gehring

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)} (W : WhitneyCover V 4)

/-- A nonnegative tent, supported in the closed twofold dilation of its cell. -/
@[expose] noncomputable def whitneyTent (i : W.ι) (x : Vec d) : ℝ :=
  max 0 (1 - dist x (W.center i) / W.side i)

/-- The unnormalized partitions vanish off their twofold open dilates. -/
theorem whitneyTent_eq_zero (i : W.ι) {x : Vec d} (h : W.side i ≤ dist x (W.center i)) :
    whitneyTent W i x = 0 := by
  unfold whitneyTent
  rw [max_eq_left]
  exact sub_nonpos.mpr ((le_div_iff₀ (W.side_pos i)).2 (by simpa only [one_mul] using h))

/-- Whitney tents are nonnegative. -/
theorem whitneyTent_nonneg (i : W.ι) (x : Vec d) : 0 ≤ whitneyTent W i x :=
  le_max_left _ _

/-- Each unnormalized weight is Lipschitz at the inverse side length scale. -/
theorem lipschitzWith_whitneyTent (i : W.ι) :
    LipschitzWith ((W.side i)⁻¹).toNNReal (whitneyTent W i) := by
  have hraw : LipschitzWith ((W.side i)⁻¹).toNNReal
      (fun x => 1 - dist x (W.center i) / W.side i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (W.side_pos i).le), Real.dist_eq]
    have he : 1 - dist x (W.center i) / W.side i -
        (1 - dist y (W.center i) / W.side i) =
          (dist y (W.center i) - dist x (W.center i)) / W.side i := by ring
    rw [he, abs_div, abs_of_pos (W.side_pos i), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ( (abs_dist_sub_le y x (W.center i)).trans_eq (dist_comm y x)) (W.side_pos i).le
  exact hraw.const_max 0

/-- The tent of any cell containing the point is at least one half there. -/
theorem half_le_whitneyTent_of_dist_le (i : W.ι) {x : Vec d}
    (hx : dist x (W.center i) ≤ W.side i / 2) : 1 / 2 ≤ whitneyTent W i x := by
  have h : dist x (W.center i) / W.side i ≤ 1 / 2 :=
    (div_le_iff₀ (W.side_pos i)).2 (by linarith)
  exact (show 1 / 2 ≤ 1 - dist x (W.center i) / W.side i by linarith).trans (le_max_right _ _)

/-- Every point of the open set has a neighborhood meeting only finitely
many of the closed twofold dilates supporting the tents. -/
theorem exists_finite_whitney_tents_near (hV : IsOpen V) (hne : Vᶜ.Nonempty)
    {x : Vec d} (hx : x ∈ V) :
    ∃ S : Finset W.ι, (S.card : ℝ) ≤ (57 : ℝ) ^ d ∧
      (∀ i ∈ S, infDist x Vᶜ / 19 ≤ W.side i) ∧
      ∀ i ∉ S, ∀ y ∈ ball x (infDist x Vᶜ / 2), whitneyTent W i y = 0 := by
  classical
  let δ := infDist x Vᶜ
  have hδ : 0 < δ := (hV.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hx)
  let T : Set W.ι := {i | (ball x (δ / 2) ∩ closedBall (W.center i) (W.side i)).Nonempty}
  have hsize (i : W.ι) (hi : i ∈ T) : δ / 19 ≤ W.side i ∧ W.side i ≤ δ / 2 ∧
      dist (W.center i) x ≤ δ := by
    obtain ⟨y, hyx, hyi⟩ := hi
    have hyx' := mem_ball.mp hyx
    have hyi' := mem_closedBall.mp hyi
    have hd₁ := infDist_le_infDist_add_dist (x := x) (y := y) (s := Vᶜ)
    have hd₂ := infDist_le_infDist_add_dist (x := y) (y := x) (s := Vᶜ)
    rw [dist_comm x y] at hd₁
    obtain ⟨hl, hu⟩ := whitney_depth_of_dist_center_le (by norm_num) W hne i hyi'
    change δ ≤ infDist y Vᶜ + dist y x at hd₁
    change infDist y Vᶜ ≤ δ + dist y x at hd₂
    have hs : W.side i ≤ δ / 2 := by linarith
    refine ⟨by linarith, hs, (dist_triangle (W.center i) y x).trans ?_⟩
    rw [dist_comm (W.center i) y]
    linarith
  have hcard (S : Finset W.ι) (hS : (↑S : Set W.ι) ⊆ T) :
      (S.card : ℝ) ≤ (57 : ℝ) ^ d := by
    have hpack := card_le_whitney_packing W S x (show 0 < δ / 19 by positivity)
      (show 0 ≤ 3 * δ / 2 by positivity)
      (fun i hi => (hsize i (hS hi)).1) (fun i hi y hy => by
        rw [mem_closedBall]
        exact (dist_triangle y (W.center i) x).trans
          (by linarith [dist_whitney_center_le W i hy, (hsize i (hS hi)).2.1,
            (hsize i (hS hi)).2.2]))
    have hratio : 2 * (3 * δ / 2) / (δ / 19) = 57 := by
      apply (div_eq_iff (show δ / 19 ≠ 0 from (show 0 < δ / 19 by positivity).ne')).2
      ring
    rwa [hratio] at hpack
  have hT : T.Finite := by
    by_contra hfin
    obtain ⟨N, hN⟩ := exists_nat_gt ((57 : ℝ) ^ d)
    obtain ⟨S, hS, hcardS⟩ := (show T.Infinite from hfin).exists_subset_card_eq N
    exact hN.not_ge (hcardS ▸ hcard S hS)
  refine ⟨hT.toFinset, hcard _ hT.coe_toFinset.subset, fun i hi =>
    (hsize i (hT.mem_toFinset.mp hi)).1, fun i hi y hy => ?_⟩
  apply whitneyTent_eq_zero W
  by_contra! hlt
  exact hi (hT.mem_toFinset.mpr ⟨y, hy, mem_closedBall.mpr hlt.le⟩)

/-- The normalized Whitney weight used to interpolate reflected cube averages. -/
@[expose] noncomputable def whitneyWeight (i : W.ι) (x : Vec d) : ℝ :=
  whitneyTent W i x / tsum (fun j => whitneyTent W j x)

/-- The unnormalized sum is bounded below uniformly on the covered set. -/
theorem half_le_tsum_whitneyTent (hV : IsOpen V) (hne : Vᶜ.Nonempty)
    {x : Vec d} (hx : x ∈ V) :
    1 / 2 ≤ tsum (fun i => whitneyTent W i x) := by
  classical
  obtain ⟨i, hi⟩ := exists_whitney_center_dist_le W hx
  obtain ⟨S, _, _, hS⟩ := exists_finite_whitney_tents_near W hV hne hx
  have hδ := (hV.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hx)
  have hs (j : W.ι) (hj : j ∉ S) := hS j hj x (mem_ball_self (half_pos hδ))
  rw [tsum_eq_sum hs]
  have hiS : i ∈ S := by
    by_contra h
    have := half_le_whitneyTent_of_dist_le W i hi
    rw [hs i h] at this
    norm_num at this
  exact (half_le_whitneyTent_of_dist_le W i hi).trans
    (Finset.single_le_sum (fun j _ => whitneyTent_nonneg W j x) hiS)

/-- The normalized weights form a partition of unity at every covered point. -/
theorem tsum_whitneyWeight (hV : IsOpen V) (hne : Vᶜ.Nonempty) {x : Vec d}
    (hx : x ∈ V) : tsum (fun i => whitneyWeight W i x) = 1 := by
  obtain ⟨S, _, _, hS⟩ := exists_finite_whitney_tents_near W hV hne hx
  have hδ := (hV.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hx)
  have hs (j : W.ι) (hj : j ∉ S) := hS j hj x (mem_ball_self (half_pos hδ))
  have hN := half_le_tsum_whitneyTent W hV hne hx
  rw [tsum_eq_sum (s := S) (fun j hj => by rw [whitneyWeight, hs j hj, zero_div])]
  simp only [whitneyWeight, ← Finset.sum_div]
  rw [← tsum_eq_sum (L := .unconditional _) hs, div_self (by linarith)]

end IsotropicDrift.Foundations.Extension
