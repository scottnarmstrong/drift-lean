/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Foundations.Extension.ExteriorObservation
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Observation radius for extension across a fixed obstacle

In Section 8, the local radius threshold ensures that the
ball used to observe the gradient stays inside the padded target ball.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE Set

variable {d : ℕ}

/-- The dilation of the observation ball in the clearing estimate (Section 8). -/
theorem four_thirds_le_cZero (hd : 3 ≤ d) : 4 / 3 ≤ cZero d := by
  have hs : 1 ≤ Real.sqrt (d : ℝ) :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)).2 (by
      norm_num
      exact_mod_cast (show 1 ≤ d by omega))
  have hc : 1 ≤ cRad d := by
    rw [cRad]
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  unfold cZero
  calc
    4 / 3 ≤ 20 * (1 : ℝ) * 10 ^ 10 * 1 := by norm_num
    _ ≤ 20 * Real.sqrt (d : ℝ) * 10 ^ 10 * cRad d := by gcongr

private theorem cZero_pos (hd : 3 ≤ d) : 0 < cZero d :=
  (by norm_num : (0 : ℝ) < 4 / 3).trans_le (four_thirds_le_cZero hd)

private theorem padded_depth_bound (hd : 3 ≤ d) {R b t : ℝ} (hR : 0 < R)
    (hb : b ≤ etaExt d * R) (ht : t ≤ 2.1 * b) :
    3 * cZero d * t ≤ 0.01 * R := by
  have hA := cZero_pos hd
  have hs : 1 ≤ Real.sqrt (d : ℝ) :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)).2 (by
      norm_num
      exact_mod_cast (show 1 ≤ d by omega))
  have hden : 0 < 6000 * Real.sqrt (d : ℝ) * cZero d := by positivity
  have hR' : (6.3 : ℝ) * R ≤ (0.01 * R) * (6000 * Real.sqrt (d : ℝ)) := by
    calc
      _ ≤ (0.01 * R) * (6000 * (1 : ℝ)) := by linarith only [hR]
      _ ≤ _ := by gcongr
  calc
    3 * cZero d * t ≤ 3 * cZero d * (2.1 * b) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ 3 * cZero d * (2.1 * (etaExt d * R)) := by gcongr
    _ ≤ 0.01 * R := by
      rw [etaExt, inv_mul_eq_div]
      rw [show 3 * cZero d * (2.1 * (R / (6000 * Real.sqrt (d : ℝ) * cZero d))) =
          ((6.3 : ℝ) * R * cZero d) / (6000 * Real.sqrt (d : ℝ) * cZero d) by ring]
      apply (div_le_iff₀ hden).2
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hR' hA.le

/-- The enlarged observation ball in Section 8 stays within the ball of radius
`1.01 R`. The covering by closed retained balls is used at Section 8, and the
depth bound on each retained ball is Section 8. -/
theorem padded_ball_subset (hd : 3 ≤ d) {Bs : Set (Label d)}
    (hne : (obstacleSet Bs)ᶜ.Nonempty)
    (hcover : ∀ x ∈ interior (obstacleSet Bs),
      ∃ β ∈ Bs, x ∈ closure (eBall β.center β.radius))
    (hdepth : ∀ β ∈ Bs, ∀ x ∈ closure (eBall β.center β.radius),
      exteriorDepth (obstacleSet Bs)ᶜ x ≤ 2.1 * β.radius)
    {z : Vec d} {R : ℝ} (hR : 0 < R)
    (hsmall : ∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall z R).Nonempty →
      β.radius ≤ etaExt d * R)
    {x : Vec d} (hx : x ∈ eBall z R ∩ interior (obstacleSet Bs)) :
    euclideanBall x (3 * cZero d * exteriorDepth (obstacleSet Bs)ᶜ x) ⊆
      euclideanBall z (1.01 * R) := by
  obtain ⟨β, hβ, hxβ⟩ := hcover x hx.2
  have hb := hsmall β hβ ⟨x, hxβ, hx.1⟩
  have ht := padded_depth_bound hd hR hb (hdepth β hβ x hxβ)
  have hx' : x ∈ euclideanBall z R \ closure (obstacleSet Bs)ᶜ := by
    rw [← GoodLambda.eBall_eq_roundBall z hR, closure_compl]
    exact ⟨hx.1, fun h => h hx.2⟩
  rw [show (1.01 : ℝ) = 1 + 0.01 by norm_num]
  exact exterior_observation_subset_ball hR (by norm_num) (cZero_pos hd) hne hx' ht

end IsotropicDrift.Foundations.ExtensionCore

end
