/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ChainAverages

/-!
# Uniform bounds for neighboring reflected averages

Section 4 of an earlier version. The reflected averages of neighboring exterior
cells differ by a single scale-invariant interior (L^1) gradient charge.
The charge regions overlap uniformly.
-/

public section

open MeasureTheory Set Metric PDE PDE.Gehring

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

/-- Open Whitney cells are balls of half their side length in the sup metric. -/
theorem whitney_cube_eq_ball {σ : ℝ} (W : WhitneyCover V σ) (i : W.ι) :
    W.cube i = ball (W.center i) (W.side i / 2) := by
  rw [ball_eq_axisCube _ (half_pos (W.side_pos i))]
  ext x
  constructor
  · intro hx j hj
    have h := hx j hj
    change W.center i j - W.side i / 2 < x j ∧ x j < W.center i j + W.side i / 2 at h
    change W.center i j - W.side i / 2 < x j ∧
      x j < W.center i j - W.side i / 2 + 2 * (W.side i / 2)
    exact ⟨h.1, by linarith [h.2]⟩
  · intro hx j hj
    have h := hx j hj
    change W.center i j - W.side i / 2 < x j ∧
      x j < W.center i j - W.side i / 2 + 2 * (W.side i / 2) at h
    change W.center i j - W.side i / 2 < x j ∧ x j < W.center i j + W.side i / 2
    exact ⟨h.1, by linarith [h.2]⟩

/-- Interior regions that can be charged by a reference exterior cell.
Distance and depth are both proportional to the exterior side length. -/
@[expose] def reflectedCharge (WE : WhitneyCover (closure V)ᶜ 4) (c M : ℝ) (i : WE.ι) :
    Set (Vec d) :=
  {x | dist x (WE.center i) ≤ M * WE.side i ∧ c * WE.side i ≤ infDist x Vᶜ}

/-- Positive-depth charge regions are inside the component. -/
theorem reflectedCharge_subset (WE : WhitneyCover (closure V)ᶜ 4) {c M : ℝ} (hc : 0 < c)
    (i : WE.ι) : reflectedCharge WE c M i ⊆ V := by
  intro x hx
  by_contra h
  have hz := infDist_zero_of_mem (show x ∈ Vᶜ from h)
  exact (mul_pos hc (WE.side_pos i)).not_ge (hx.2.trans_eq hz)

/-- The charge regions of the distinct exterior reference cells have
uniformly bounded overlap. -/
theorem card_le_reflectedCharge_overlap (WE : WhitneyCover (closure V)ᶜ 4)
    {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (z : Vec d) (S : Finset WE.ι)
    (hS : ∀ i ∈ S, z ∈ reflectedCharge WE c M i) :
    (S.card : ℝ) ≤ (2 * (M + 1 / 2) * M / c) ^ d := by
  by_cases he : S = ∅
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr he
  exact card_le_cells_near_interior_point WE S hc hM
    ((mul_pos hc (WE.side_pos j)).trans_le (hS j hj).2)
    (fun i hi => (hS i hi).2) (fun i hi => (hS i hi).1)

private theorem ball_subset_charge_of_depth {c M s R : ℝ} {w : Vec d}
    {WE : WhitneyCover (closure V)ᶜ 4} {i : WE.ι}
    (hs : s = WE.side i) (hnear : dist w (WE.center i) + R ≤ M * s)
    (hdep : c * s + R ≤ infDist w Vᶜ) :
    ball w R ⊆ reflectedCharge WE c M i := by
  subst s
  intro y hy
  have hdist := mem_ball.mp hy
  refine ⟨(dist_triangle y w (WE.center i)).trans (by linarith), ?_⟩
  have h := infDist_le_infDist_add_dist (x := w) (y := y) (s := Vᶜ)
  rw [dist_comm w y] at h
  linarith

/-- Neighboring exterior cells of small scale have reflected means whose
difference is controlled by the gradient on one bounded-overlap region.
The constants are chosen before the component and its Whitney covers. -/
theorem exists_reflection_with_average_estimates {A κ : ℝ}
    (hA : 0 ≤ A) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Set (Vec d)}, HasUniformPaths V A κ → Vᶜ.Nonempty →
      ∀ (WI : WhitneyCover V 4) (WE : WhitneyCover (closure V)ᶜ 4)
        {a b : Vec d}, a ∈ V → b ∈ V →
      ∃ R : {i : WE.ι // 24 * WE.side i ≤ dist a b} → WI.ι,
        (∀ i, κ / 9 * WE.side i.1 ≤ WI.side (R i) ∧ WI.side (R i) ≤ 4 * WE.side i.1 ∧
          dist (WE.center i.1) (WI.center (R i)) ≤ 13 * WE.side i.1) ∧
        ∀ (i j : {i : WE.ι // 24 * WE.side i ≤ dist a b}),
          (closedBall (WE.center i.1) (2 * WE.side i.1) ∩
            closedBall (WE.center j.1) (2 * WE.side j.1)).Nonempty →
          ∀ u : W1pFunction V 1,
            |integralAverage (WI.cube (R i)) u.toFun -
              integralAverage (WI.cube (R j)) u.toFun| ≤
              C * (WE.side i.1 / WE.side i.1 ^ d) *
                ∫ x in reflectedCharge WE (κ ^ 2 / 144) ((2 * A + 1) * 100 + 12) i.1,
                  vecEuclideanNorm (u.grad x) := by
  obtain ⟨N, hN⟩ := exists_reflection_and_chains (d := d) hA hκ hκ₁
  let η : ℝ := κ ^ 2 / 72
  let M := (2 * A + 1) * 100 + 12
  let D₀ := (2 : ℝ) ^ d * Real.sqrt (d : ℝ)
  let C := (η ^ d)⁻¹ * D₀ * (28 + (6 * (N : ℝ) + 6) * η)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η ≤ κ / 72 := by
    dsimp [η]
    nlinarith [mul_le_mul_of_nonneg_left hκ₁ hκ.le]
  have hc : 0 < κ ^ 2 / 144 := by positivity
  have hM : 112 ≤ M := by dsimp [M]; linarith
  refine ⟨C, by dsimp [C, D₀]; positivity, ?_⟩
  intro V hV hVn WI WE a b ha hb
  obtain ⟨R, hR, hchains⟩ := hN hV hVn WI WE ha hb
  refine ⟨R, hR, fun i j hij u => ?_⟩
  let s := WE.side i.1
  let r := η * s
  let Q := reflectedCharge WE (κ ^ 2 / 144) M i.1
  let r₀ := WI.side (R i) / 2
  let r₁ := WI.side (R j) / 2
  have hs : 0 < s := WE.side_pos _
  have hr : 0 < r := mul_pos hη hs
  obtain ⟨hsij, hsji⟩ := sides_le_of_exterior_whitney_neighbors WE ⟨a, ha⟩ hij
  have hjκ : κ * s ≤ 6 * (κ * WE.side j.1) := by
    have h := mul_le_mul_of_nonneg_left hsij hκ.le
    change κ * s ≤ κ * (6 * WE.side j.1) at h
    convert h using 1
    ring
  have hr₀ : r / 2 ≤ r₀ := by
    dsimp [r, r₀, s]
    have h := mul_le_mul_of_nonneg_right hη₁ hs.le
    nlinarith only [h, (hR i).1, mul_pos hκ hs]
  have hr₁ : r / 2 ≤ r₁ := by
    dsimp only [r, r₁]
    have h := mul_le_mul_of_nonneg_right hη₁ hs.le
    nlinarith only [h, hjκ, (hR j).1, mul_pos hκ hs, mul_pos hκ (WE.side_pos j.1)]
  have hr₀up : r₀ ≤ 2 * s := by dsimp [r₀, s]; linarith [(hR i).2.1]
  have hr₁up : r₁ ≤ 12 * s := by dsimp [r₁, s]; linarith [(hR j).2.1, hsji]
  obtain ⟨z, hz0, hzN, hstep, hcharge⟩ := hchains i j hij
  have hQ : Q ⊆ V := reflectedCharge_subset WE hc _
  have hcz (k : Fin (N + 1)) : ball (z k) (3 * r / 2) ⊆ Q := by
    apply ball_subset_charge_of_depth (s := s) rfl
    · have hη' : η ≤ 1 / 72 := hη₁.trans (by linarith)
      have hh := mul_le_mul_of_nonneg_right hη' hs.le
      dsimp only [r, M]
      exact (add_le_add (hcharge k).1 (show 3 * (η * s) / 2 ≤ 12 * s by linarith)).trans_eq (by ring)
    · have he : κ ^ 2 / 144 * s + 3 * r / 2 = 2 * r := by dsimp [r, η]; ring
      rw [he]
      exact (hcharge k).2
  have hs_i : dist (WI.center (R i)) (WE.center i.1) ≤ 13 * s :=
    (dist_comm _ _).trans_le (hR i).2.2
  have hs_j : dist (WI.center (R j)) (WE.center i.1) ≤ 92 * s := by
    obtain ⟨x, hxi, hxj⟩ := hij
    have hEij : dist (WE.center j.1) (WE.center i.1) ≤ 2 * WE.side j.1 + 2 * s :=
      (dist_triangle _ x _).trans (add_le_add
        ((dist_comm _ _).trans_le (mem_closedBall.mp hxj)) (mem_closedBall.mp hxi))
    refine (dist_triangle _ (WE.center j.1) _).trans ?_
    have hrev := (dist_comm (WI.center (R j)) (WE.center j.1)).trans_le (hR j).2.2
    linarith only [hrev, hEij, hsji]
  have hδ₀ := (whitney_center_depth (by norm_num) WI hVn (R i)).1
  have hδ₁ := (whitney_center_depth (by norm_num) WI hVn (R j)).1
  have hκc : κ ^ 2 / 144 ≤ κ / 144 := by nlinarith [mul_le_mul_of_nonneg_left hκ₁ hκ.le]
  have hE₀ : ball (z 0) r₀ ⊆ Q := by
    rw [hz0]
    apply ball_subset_charge_of_depth (s := s) rfl
    · linarith [mul_le_mul_of_nonneg_right hM hs.le]
    · have hh := mul_le_mul_of_nonneg_right hκc hs.le
      dsimp only [r₀]
      nlinarith only [hh, hδ₀, (hR i).1, mul_pos hκ hs]
  have hE₁ : ball (z (Fin.last N)) r₁ ⊆ Q := by
    rw [hzN]
    apply ball_subset_charge_of_depth (s := s) rfl
    · linarith [mul_le_mul_of_nonneg_right hM hs.le]
    · have hh := mul_le_mul_of_nonneg_right hκc hs.le
      dsimp only [r₁]
      nlinarith only [hh, hjκ, hδ₁, (hR j).1, mul_pos hκ (WE.side_pos j.1)]
  have hh := abs_average_sub_average_le_of_cubeChain z hr hr₀ hr₁ hQ hE₀ hE₁ hcz hstep u
  rw [hz0, hzN] at hh
  rw [whitney_cube_eq_ball, whitney_cube_eq_ball]
  have hI : 0 ≤ ∫ x in Q, vecEuclideanNorm (u.grad x) :=
    integral_nonneg fun _ => vecEuclideanNorm_nonneg _
  refine hh.trans ?_
  calc
    _ ≤ (r ^ d)⁻¹ * D₀ * ((28 + (6 * (N : ℝ) + 6) * η) * s) *
        ∫ x in Q, vecEuclideanNorm (u.grad x) := by
      apply mul_le_mul_of_nonneg_right _ hI
      have hcc : 0 ≤ (r ^ d)⁻¹ * D₀ := by dsimp [D₀]; positivity
      apply mul_le_mul_of_nonneg_left _ hcc
      dsimp only [r]
      nlinarith only [hr₀up, hr₁up]
    _ = _ := by
      dsimp only [r, C, Q]
      rw [mul_pow, mul_inv_rev]
      ring

end IsotropicDrift.Foundations.Extension
