/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.UniformChains

/-!
# Quantitative reflection chains

the extension operators (Section 4 of an earlier version). Consecutive reflected cell centers can be joined by a
uniformly bounded number of interior balls whose radius and distance from the
exterior reference cell are both controlled by its side length.
-/

public section

open Set Metric PDE PDE.Gehring

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

private theorem center_mem {W : Set (Vec d)} (F : WhitneyCover W 4) (i : F.ι) :
    F.center i ∈ W := by
  apply F.closedDilate_subset i
  change F.center i ∈ closedCenteredAxisCube (F.center i) (4 * F.side i)
  have hpos := mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (F.side_pos i).le
  rw [closedCenteredAxisCube_eq_closedBall _ hpos]
  exact mem_closedBall_self hpos

/-- Fix two interior size witnesses and reflect all sufficiently small exterior
Whitney cubes. Reflections of neighboring exterior cubes can be connected by
uniformly many overlapping interior balls at the exterior scale. -/
theorem exists_reflection_and_chains {A κ : ℝ}
    (hA : 0 ≤ A) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ N : ℕ, ∀ {V : Set (Vec d)}, HasUniformPaths V A κ → Vᶜ.Nonempty →
      ∀ (WI : WhitneyCover V 4) (WE : WhitneyCover (closure V)ᶜ 4)
        {a b : Vec d}, a ∈ V → b ∈ V →
      ∃ R : {i : WE.ι // 24 * WE.side i ≤ dist a b} → WI.ι,
      (∀ i, κ / 9 * WE.side i.1 ≤ WI.side (R i) ∧ WI.side (R i) ≤ 4 * WE.side i.1 ∧
        dist (WE.center i.1) (WI.center (R i)) ≤ 13 * WE.side i.1) ∧
      ∀ (i j : {i : WE.ι // 24 * WE.side i ≤ dist a b}),
        (closedBall (WE.center i.1) (2 * WE.side i.1) ∩
          closedBall (WE.center j.1) (2 * WE.side j.1)).Nonempty →
        ∃ z : Fin (N + 1) → Vec d,
          z 0 = WI.center (R i) ∧ z (Fin.last N) = WI.center (R j) ∧
          (∀ k : Fin N, dist (z k.castSucc) (z k.succ) ≤ (κ ^ 2 / 72) * WE.side i.1) ∧
          ∀ k, dist (z k) (WE.center i.1) ≤ ((2 * A + 1) * 100) * WE.side i.1 ∧
            2 * ((κ ^ 2 / 72) * WE.side i.1) ≤ infDist (z k) Vᶜ := by
  classical
  obtain ⟨N, hN⟩ := exists_deep_ball_chain (d := d) hA hκ hκ₁
    (show 0 < κ / 18 by positivity) (show (0 : ℝ) ≤ 100 by norm_num)
  refine ⟨N, ?_⟩
  intro V hV hVn WI WE a b ha hb
  have hEn : ((closure V)ᶜ)ᶜ.Nonempty := by
    rw [compl_compl]
    exact ⟨a, subset_closure ha⟩
  have href (i : {i : WE.ι // 24 * WE.side i ≤ dist a b}) :=
    exists_reflected_whitney_cube hV hVn hκ WI WE i.1 ha hb i.2
  choose R hR using href
  refine ⟨R, hR, fun i j ⟨x, hxi, hxj⟩ => ?_⟩
  have hi := whitney_depth_of_dist_center_le (by norm_num) WE hEn i.1 (mem_closedBall.mp hxi)
  have hj := whitney_depth_of_dist_center_le (by norm_num) WE hEn j.1 (mem_closedBall.mp hxj)
  have hsij : WE.side i.1 ≤ 6 * WE.side j.1 := by linarith [WE.side_pos j.1, hi.1, hj.2]
  have hsji : WE.side j.1 ≤ 6 * WE.side i.1 := by linarith [WE.side_pos i.1, hi.2, hj.1]
  have hdist := dist_triangle (WE.center i.1) x (WE.center j.1)
  rw [dist_comm (WE.center i.1) x] at hdist
  have hdist' := hdist.trans (add_le_add (mem_closedBall.mp hxi) (mem_closedBall.mp hxj))
  have hxi' : dist (WE.center i.1) (WI.center (R i)) ≤ 100 * WE.side i.1 :=
    (hR i).2.2.trans (by linarith [WE.side_pos i.1])
  have hxj' : dist (WE.center i.1) (WI.center (R j)) ≤ 100 * WE.side i.1 :=
    (dist_triangle (WE.center i.1) (WE.center j.1) (WI.center (R j))).trans
      (by linarith [hdist', (hR j).2.2])
  have hdi := (whitney_center_depth (by norm_num) WI hVn (R i)).1
  have hdj := (whitney_center_depth (by norm_num) WI hVn (R j)).1
  have hbi : κ / 18 * WE.side i.1 ≤ infDist (WI.center (R i)) Vᶜ := by
    nlinarith [(hR i).1, mul_pos hκ (WE.side_pos i.1)]
  have hbj : κ / 18 * WE.side i.1 ≤ infDist (WI.center (R j)) Vᶜ := by
    nlinarith [(hR j).1, mul_le_mul_of_nonneg_left hsij hκ.le]
  obtain ⟨z, hz0, hzN, hstep, hcharge⟩ := hN hV (WE.side_pos i.1)
    (center_mem WI (R i)) (center_mem WI (R j)) hxi' hxj' hbi hbj
  have hη : κ * (κ / 18) / 4 = κ ^ 2 / 72 := by ring
  rw [hη] at hstep hcharge
  exact ⟨z, hz0, hzN, hstep, hcharge⟩

end IsotropicDrift.Foundations.Extension
