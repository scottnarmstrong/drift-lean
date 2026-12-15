/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Analysis.Gehring.Overlap

/-!
# Whitney geometry for component extension

Section 4 of an earlier version. Extend EllipticRegularityLean's dyadic Whitney selection to proper open
sets, in particular the unbounded exterior of a bounded component. The metric in
this module is the coordinate sup metric of the dyadic cubes.
-/

public section

open Set Metric PDE PDE.Gehring

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

/-- EllipticRegularityLean's closed centered axis cubes are closed balls in the coordinate sup metric. -/
theorem closedCenteredAxisCube_eq_closedBall (c : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    closedCenteredAxisCube c r = closedBall c r := by
  ext x
  rw [mem_closedBall, dist_pi_le_iff hr]
  constructor
  · intro hx i
    have hi := hx i (mem_univ i)
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · intro hx i _
    have hi := hx i
    rw [Real.dist_eq, abs_le] at hi
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- The half-open cube is contained in the closed ball of its half side length. -/
theorem dist_dyadicCenter_le {n : ℤ} {m : Fin d → ℤ} {x : Vec d}
    (hx : x ∈ dyadicCube n m) : dist x (dyadicCenter n m) ≤ (2 : ℝ) ^ n / 2 := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have hi := hx i
  rw [Real.dist_eq, abs_le]
  simp only [dyadicCenter]
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

private theorem exists_wSel_mem_of_compl_nonempty (hd : 0 < d) (hV : IsOpen V)
    (hne : Vᶜ.Nonempty) {σ : ℝ} (hσ : 1 ≤ σ) {x : Vec d} (hx : x ∈ V) :
    ∃ q, WSel V σ q ∧ x ∈ dyadicCube q.1 q.2 := by
  let fl : ℤ → Fin d → ℤ := fun n i => ⌊x i / 2 ^ n⌋
  let P : ℤ → Prop := fun n => WAdm V σ (n, fl n)
  have hP : ∃ n, P n := by
    have hx' : x ∈ V ∩ ball x 1 := ⟨hx, mem_ball_self zero_lt_one⟩
    obtain ⟨q, hq, hmem⟩ := exists_wSel_mem hd (hV.inter isOpen_ball)
      (isBounded_ball.subset inter_subset_right) hσ hx'
    have hfl : q.2 = fl q.1 := funext (eq_floor_of_mem_dyadicCube hmem)
    refine ⟨q.1, ?_⟩
    change WAdm V σ (q.1, fl q.1)
    rw [← hfl]
    exact hq.1.trans inter_subset_left
  obtain ⟨y, hy⟩ := hne
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 * dist y x) (by norm_num : (1 : ℝ) < 2)
  have hbdd : ∃ B : ℤ, ∀ n, P n → n ≤ B := by
    refine ⟨K, fun n hn => ?_⟩
    by_contra! hlt
    have hpow : (2 : ℝ) ^ K ≤ 2 ^ n := by
      rw [← zpow_natCast]
      exact dyadicSide_le_of_le hlt.le
    have hxcenter := dist_dyadicCenter_le (mem_dyadicCube_floor n x)
    have ht := dist_triangle y x (dyadicCenter n (fl n))
    have hs : 0 < (2 : ℝ) ^ n := dyadicSide_pos n
    have hyball : y ∈ closedBall (dyadicCenter n (fl n)) (σ * 2 ^ n) := by
      rw [mem_closedBall]
      exact ht.trans (by nlinarith)
    apply hy
    apply hn
    rw [closedCenteredAxisCube_eq_closedBall _ (by positivity)]
    exact hyball
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd hbdd hP
  refine ⟨(n, fl n), ⟨hn, ?_⟩, mem_dyadicCube_floor n x⟩
  intro hadm
  have hxparent := dyadicCube_subset_of_sub (dyadicSub_parent n (fl n))
    (mem_dyadicCube_floor n x)
  have hfl : dyadicParent (fl n) = fl (n + 1) :=
    funext (eq_floor_of_mem_dyadicCube hxparent)
  have h := hmax (n + 1) (by
    change WAdm V σ (n + 1, fl (n + 1))
    rw [← hfl]
    exact hadm)
  omega

/-- Any proper open set, including an unbounded exterior, has EllipticRegularityLean's Whitney cover. -/
theorem exists_whitneyCover_of_compl_nonempty (hd : 0 < d) (hV : IsOpen V)
    (hne : Vᶜ.Nonempty) {σ : ℝ} (hσ : 1 ≤ σ) : Nonempty (WhitneyCover V σ) := by
  let I : Set (ℤ × (Fin d → ℤ)) := {q | WSel V σ q}
  refine ⟨{
    ι := I
    scale := fun i => i.1.1
    index := fun i => i.1.2
    cube_disjoint := fun _ _ hij =>
      disjoint_of_wSel (by linarith) (Subtype.property _) (Subtype.property _)
        (fun h => hij (Subtype.ext h))
    cover := ?_
    closedDilate_subset := fun i => i.2.1
    exists_not_mem := fun i => exists_out_of_wSel i.2 }⟩
  intro x hx
  obtain ⟨q, hq, hmem⟩ := exists_wSel_mem_of_compl_nonempty hd hV hne hσ hx
  exact mem_iUnion.mpr ⟨⟨q, hq⟩, hmem⟩

/-- Each point belongs to a closed Whitney cell of half-side radius in the sup metric. -/
theorem exists_whitney_center_dist_le {σ : ℝ} (W : WhitneyCover V σ) {x : Vec d}
    (hx : x ∈ V) : ∃ i, dist x (W.center i) ≤ W.side i / 2 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (W.cover hx)
  exact ⟨i, dist_dyadicCenter_le hi⟩

/-- The center depth of a Whitney cube is comparable to its side. -/
theorem whitney_center_depth {σ : ℝ} (hσ : 1 ≤ σ) (W : WhitneyCover V σ)
    (hne : Vᶜ.Nonempty) (i : W.ι) :
    σ * W.side i ≤ infDist (W.center i) Vᶜ ∧
      infDist (W.center i) Vᶜ ≤ (4 * σ + 1) * W.side i / 2 := by
  have hs := W.side_pos i
  constructor
  · rw [le_infDist hne]
    intro y hy
    by_contra! hlt
    apply hy
    apply W.closedDilate_subset i
    change y ∈ closedCenteredAxisCube (W.center i) (σ * W.side i)
    rw [closedCenteredAxisCube_eq_closedBall _ (by positivity), mem_closedBall, dist_comm]
    exact hlt.le
  · obtain ⟨y, hy, hyV⟩ := W.exists_not_mem i
    change y ∈ closedCenteredAxisCube (W.center i) ((4 * σ + 1) * W.side i / 2) at hy
    rw [closedCenteredAxisCube_eq_closedBall _ (by positivity), mem_closedBall, dist_comm] at hy
    exact (infDist_le_dist_of_mem hyV).trans hy

/-- Depth bounds at every point near the cube center, with an explicit radius loss. -/
theorem whitney_depth_of_dist_center_le {σ : ℝ} (hσ : 1 ≤ σ) (W : WhitneyCover V σ)
    (hne : Vᶜ.Nonempty) (i : W.ι) {x : Vec d} {R : ℝ}
    (hx : dist x (W.center i) ≤ R) :
    σ * W.side i - R ≤ infDist x Vᶜ ∧
      infDist x Vᶜ ≤ (4 * σ + 1) * W.side i / 2 + R := by
  obtain ⟨hl, hu⟩ := whitney_center_depth hσ W hne i
  have h1 : infDist (W.center i) Vᶜ ≤ infDist x Vᶜ + R :=
    infDist_le_infDist_add_dist.trans (add_le_add_right ((dist_comm _ _).trans_le hx) _)
  have h2 : infDist x Vᶜ ≤ infDist (W.center i) Vᶜ + R :=
    infDist_le_infDist_add_dist.trans (add_le_add_right hx _)
  exact ⟨by linarith, by linarith⟩

end IsotropicDrift.Foundations.Extension
