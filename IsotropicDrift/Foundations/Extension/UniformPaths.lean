/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.WhitneyGeometry

/-!
# Interior depth from the component paths

The length and clearance estimates of the extension operators (Section 4 of an earlier version) give interior points
near exterior Whitney cubes and uniformly deep paths between such points.
This module uses the sup metric to match the Whitney selection. The continuous
path is parameterized at speed at most one in that metric.
-/

public section

open Set Metric PDE PDE.Gehring

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

/-- Quantitative connectivity by paths with clearance from the complement.
The manuscript provides such paths via its length and boundary depth bounds. -/
@[expose] def HasUniformPaths (V : Set (Vec d)) (A κ : ℝ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∃ (L : ℝ) (γ : ℝ → Vec d),
    0 ≤ L ∧ L ≤ A * dist x y ∧ γ 0 = x ∧ γ L = y ∧
    LipschitzOnWith 1 γ (Icc 0 L) ∧
    ∀ t ∈ Icc 0 L, κ * min t (L - t) ≤ infDist (γ t) Vᶜ

/-- Uniform paths measured with the Euclidean norm on the library carrier. -/
@[expose] def HasEuclideanUniformPaths (V : Set (Vec d)) (A κ : ℝ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∃ (L : ℝ) (γ : ℝ → Vec d),
      0 ≤ L ∧ L ≤ A * vecEuclideanNorm (x - y) ∧ γ 0 = x ∧ γ L = y ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, vecEuclideanNorm (γ s - γ t) ≤ |s - t|) ∧
      ∀ t ∈ Icc 0 L, ∀ z ∈ Vᶜ, κ * min t (L - t) ≤ vecEuclideanNorm (γ t - z)

/-- Euclidean arclength and Euclidean clearance give the path hypotheses for
the axis-dyadic Whitney geometry, with the explicit dimension factors. -/
theorem hasUniformPaths_of_euclidean {A κ : ℝ} (hd : 0 < d) (hA : 0 ≤ A)
    (hne : Vᶜ.Nonempty) (hV : HasEuclideanUniformPaths V A κ) :
    HasUniformPaths V (A * Real.sqrt (d : ℝ)) (κ / Real.sqrt (d : ℝ)) := by
  intro x hx y hy
  obtain ⟨L, γ, hL, hLen, h0, h1, hLip, hdepth⟩ := hV x hx y hy
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hd)
  refine ⟨L, γ, hL, ?_, h0, h1, ?_, ?_⟩
  · refine hLen.trans ?_
    rw [dist_eq_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (vecEuclideanNorm_le_sqrt_natCast_mul_norm _) hA
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans (hLip s hs t ht)
  · intro t ht
    rw [le_infDist hne]
    intro z hz
    rw [dist_eq_norm]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hsd).2
    have h := (hdepth t ht z hz).trans (vecEuclideanNorm_le_sqrt_natCast_mul_norm _)
    simpa only [mul_comm (Real.sqrt (d : ℝ))] using h

private theorem dist_le_of_unit_lipschitz {L : ℝ} {γ : ℝ → Vec d}
    (hγ : LipschitzOnWith 1 γ (Icc 0 L)) {s t : ℝ}
    (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    dist (γ s) (γ t) ≤ |s - t| := by
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hγ.dist_le_mul s hs t ht

/-- A path joining two points at depth at least (r) can be kept at depth
at least (kappa r/2) along its entire length. -/
theorem exists_deep_uniform_path {A κ r : ℝ} (hV : HasUniformPaths V A κ)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hr : 0 < r) {x y : Vec d}
    (hx : x ∈ V) (hy : y ∈ V)
    (hxd : r ≤ infDist x Vᶜ) (hyd : r ≤ infDist y Vᶜ) :
    ∃ (L : ℝ) (γ : ℝ → Vec d),
      0 ≤ L ∧ L ≤ A * dist x y ∧ γ 0 = x ∧ γ L = y ∧
      LipschitzOnWith 1 γ (Icc 0 L) ∧
      ∀ t ∈ Icc 0 L, κ * r / 2 ≤ infDist (γ t) Vᶜ := by
  obtain ⟨L, γ, hL, hLd, h0, h1, hlip, hdep⟩ := hV x hx y hy
  refine ⟨L, γ, hL, hLd, h0, h1, hlip, fun t ht => ?_⟩
  have hk : κ * r / 2 ≤ r / 2 := by nlinarith
  by_cases ht₀ : t ≤ r / 2
  · have hd := dist_le_of_unit_lipschitz hlip (left_mem_Icc.mpr hL) ht
    rw [h0, zero_sub, abs_neg, abs_of_nonneg ht.1] at hd
    have h := infDist_le_infDist_add_dist (x := x) (y := γ t) (s := Vᶜ)
    linarith
  by_cases ht₁ : L - t ≤ r / 2
  · have hd := dist_le_of_unit_lipschitz hlip (right_mem_Icc.mpr hL) ht
    rw [h1, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hd
    have h := infDist_le_infDist_add_dist (x := y) (y := γ t) (s := Vᶜ)
    linarith
  have hm : r / 2 ≤ min t (L - t) :=
    le_min (le_of_not_ge ht₀) (le_of_not_ge ht₁)
  calc
    κ * r / 2 = κ * (r / 2) := by ring
    _ ≤ κ * min t (L - t) := mul_le_mul_of_nonneg_left hm hκ.le
    _ ≤ infDist (γ t) Vᶜ := hdep t ht

/-- A point within (9r) of the domain has an interior point at depth
(kappa r) within (11r), provided the domain contains points (24r) apart. -/
theorem exists_nearby_interior_point {A κ r : ℝ} (hV : HasUniformPaths V A κ)
    (hκ : 0 < κ) (hr : 0 < r) {a b x : Vec d} (ha : a ∈ V) (hb : b ∈ V)
    (hab : 24 * r ≤ dist a b) (hx : infDist x V ≤ 9 * r) :
    ∃ z ∈ V, dist x z ≤ 11 * r ∧ κ * r ≤ infDist z Vᶜ := by
  have hnear : infDist x V < 10 * r := by linarith
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff ⟨a, ha⟩).mp hnear
  have hfar : ∃ w ∈ V, 12 * r ≤ dist x w := by
    by_cases h : 12 * r ≤ dist x a
    · exact ⟨a, ha, h⟩
    · refine ⟨b, hb, ?_⟩
      have ht := dist_triangle a x b
      rw [dist_comm a x] at ht
      linarith [lt_of_not_ge h]
  obtain ⟨w, hw, hxw⟩ := hfar
  obtain ⟨L, γ, hL, _, h0, h1, hlip, hdep⟩ := hV y hy w hw
  have hyw := dist_le_of_unit_lipschitz hlip (left_mem_Icc.mpr hL) (right_mem_Icc.mpr hL)
  rw [h0, h1, zero_sub, abs_neg, abs_of_nonneg hL] at hyw
  have hlong : 2 * r ≤ L := by linarith [dist_triangle x y w]
  have hmem : r ∈ Icc 0 L := ⟨hr.le, by linarith⟩
  have hdepth := hdep r hmem
  rw [min_eq_left (by linarith : r ≤ L - r)] at hdepth
  have hz : γ r ∈ V := by
    by_contra h
    have hzero := infDist_zero_of_mem (show γ r ∈ Vᶜ from h)
    linarith [mul_pos hκ hr]
  have hyr := dist_le_of_unit_lipschitz hlip (left_mem_Icc.mpr hL) hmem
  rw [h0, zero_sub, abs_neg, abs_of_nonneg hr.le] at hyr
  exact ⟨γ r, hz, (dist_triangle x y (γ r)).trans (by linarith), hdepth⟩

private theorem exterior_compl_nonempty (h : V.Nonempty) : ((closure V)ᶜ)ᶜ.Nonempty := by
  rw [compl_compl]
  exact h.closure

/-- Every sufficiently small exterior Whitney cube has a nearby interior
Whitney cube of comparable size. All constants are independent of chart covers. -/
theorem exists_reflected_whitney_cube {A κ : ℝ} (hV : HasUniformPaths V A κ)
    (hne : Vᶜ.Nonempty) (hκ : 0 < κ) (WI : WhitneyCover V 4)
    (WE : WhitneyCover (closure V)ᶜ 4) (i : WE.ι)
    {a b : Vec d} (ha : a ∈ V) (hb : b ∈ V) (hab : 24 * WE.side i ≤ dist a b) :
    ∃ j : WI.ι, κ / 9 * WE.side i ≤ WI.side j ∧ WI.side j ≤ 4 * WE.side i ∧
      dist (WE.center i) (WI.center j) ≤ 13 * WE.side i := by
  have hdepth := (whitney_center_depth (by norm_num) WE
    (exterior_compl_nonempty ⟨a, ha⟩) i).2
  rw [compl_compl, infDist_closure] at hdepth
  obtain ⟨z, hz, hzx, hzdepth⟩ := exists_nearby_interior_point hV hκ (WE.side_pos i)
    ha hb hab (hdepth.trans (by linarith [WE.side_pos i]))
  obtain ⟨j, hzj⟩ := exists_whitney_center_dist_le WI hz
  have hE : WE.center i ∈ (closure V)ᶜ := by
    apply WE.closedDilate_subset i
    change WE.center i ∈ closedCenteredAxisCube (WE.center i) (4 * WE.side i)
    rw [closedCenteredAxisCube_eq_closedBall _ (mul_nonneg (by norm_num) (WE.side_pos i).le)]
    exact mem_closedBall_self (mul_nonneg (by norm_num) (WE.side_pos i).le)
  have hout : WE.center i ∈ Vᶜ := fun h => hE (subset_closure h)
  have hupper := (infDist_le_dist_of_mem (x := z) hout)
  rw [dist_comm] at hupper
  obtain ⟨hl, hu⟩ := whitney_depth_of_dist_center_le (by norm_num) WI hne j hzj
  refine ⟨j, ?_, ?_, ?_⟩
  · linarith
  · linarith [WE.side_pos i]
  · exact (dist_triangle (WE.center i) z (WI.center j)).trans (by linarith)

end IsotropicDrift.Foundations.Extension
