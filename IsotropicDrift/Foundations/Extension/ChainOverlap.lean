/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ReflectedChains

/-!
# Overlap bounds for reflected Whitney chains

Section 4 of an earlier version. Chain balls have bounded multiplicity because
their depths and distances from the parent exterior cube are comparable to
its side. A separate packing estimate controls the number of neighbors of
each exterior cube, so counting chains by ordered pairs also has bounded
multiplicity.
-/

public section

open Set Metric PDE PDE.Gehring

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

/-- Exterior Whitney cubes with meeting fourfold closed dilates have comparable side lengths. -/
theorem sides_le_of_exterior_whitney_neighbors (WE : WhitneyCover (closure V)ᶜ 4)
    (hne : V.Nonempty) {i j : WE.ι}
    (hij : (closedBall (WE.center i) (2 * WE.side i) ∩
      closedBall (WE.center j) (2 * WE.side j)).Nonempty) :
    WE.side i ≤ 6 * WE.side j ∧ WE.side j ≤ 6 * WE.side i := by
  have hEn : ((closure V)ᶜ)ᶜ.Nonempty := by
    rw [compl_compl]
    exact hne.closure
  obtain ⟨x, hxi, hxj⟩ := hij
  have hi := whitney_depth_of_dist_center_le (by norm_num) WE hEn i (mem_closedBall.mp hxi)
  have hj := whitney_depth_of_dist_center_le (by norm_num) WE hEn j (mem_closedBall.mp hxj)
  constructor
  · linarith [WE.side_pos j, hi.1, hj.2]
  · linarith [WE.side_pos i, hi.2, hj.1]

/-- Each exterior Whitney cube meets at most (204^d) fourfold closed dilates
of other exterior Whitney cubes, counting the original cube if present. -/
theorem card_le_exterior_whitney_neighbors (WE : WhitneyCover (closure V)ᶜ 4)
    (hne : V.Nonempty) (i : WE.ι) (S : Finset WE.ι)
    (hS : ∀ j ∈ S, (closedBall (WE.center i) (2 * WE.side i) ∩
      closedBall (WE.center j) (2 * WE.side j)).Nonempty) :
    (S.card : ℝ) ≤ (204 : ℝ) ^ d := by
  have hside := WE.side_pos i
  have hcomp (j : WE.ι) (hj : j ∈ S) :=
    sides_le_of_exterior_whitney_neighbors WE hne (hS j hj)
  have hpack := card_le_whitney_packing WE S (WE.center i) (show 0 < WE.side i / 6 by positivity)
    (show 0 ≤ 17 * WE.side i by positivity) (fun j hj => by linarith [(hcomp j hj).1])
    (fun j hj y hy => by
      obtain ⟨x, hxi, hxj⟩ := hS j hj
      rw [mem_closedBall]
      have hdji : dist (WE.center j) (WE.center i) ≤ 2 * WE.side j + 2 * WE.side i :=
        (dist_triangle _ x _).trans (add_le_add
          ((dist_comm _ _).trans_le (mem_closedBall.mp hxj)) (mem_closedBall.mp hxi))
      exact (dist_triangle y (WE.center j) (WE.center i)).trans
        (by linarith [dist_whitney_center_le WE j hy, (hcomp j hj).2]))
  have hratio : 2 * (17 * WE.side i) / (WE.side i / 6) = 204 := by field_simp; ring
  rw [hratio] at hpack
  exact hpack

/-- Chain locations with clearance twice their working scale have bounded
multiplicity even after enlarging their working balls by a factor (3/2).
The index of a ball is the exterior cube to which it is charged. -/
theorem card_le_chain_ball_overlap (WE : WhitneyCover (closure V)ᶜ 4)
    (S : Finset WE.ι) {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R)
    (z : Vec d) (w : WE.ι → Vec d)
    (hdepth : ∀ i ∈ S, 2 * (η * WE.side i) ≤ infDist (w i) Vᶜ)
    (hnear : ∀ i ∈ S, dist (w i) (WE.center i) ≤ R * WE.side i)
    (hz : ∀ i ∈ S, dist z (w i) ≤ (3 / 2) * (η * WE.side i)) :
    (S.card : ℝ) ≤
      (2 * (R + 3 / 2 * η + 1 / 2) * (R + 3 / 2 * η) / (η / 2)) ^ d := by
  have hpos : 0 < η / 2 := by positivity
  by_cases hempty : S = ∅
  · rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  have hd (i : WE.ι) (hi : i ∈ S) : η / 2 * WE.side i ≤ infDist z Vᶜ := by
    have h := infDist_le_infDist_add_dist (x := w i) (y := z) (s := Vᶜ)
    rw [dist_comm] at h
    linarith [hdepth i hi, hz i hi]
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  apply card_le_cells_near_interior_point WE S hpos (show 0 ≤ R + 3 / 2 * η by positivity)
    ((mul_pos hpos (WE.side_pos i)).trans_le (hd i hi)) hd
  intro j hj
  exact (dist_triangle z (w j) (WE.center j)).trans (by linarith [hz j hj, hnear j hj])

end IsotropicDrift.Foundations.Extension
