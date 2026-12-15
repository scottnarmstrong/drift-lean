/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Quotient-distance cutoff for the cube trial

The ramp in Section 8 uses the closed ball of radius `6 r̂`
and is supported in the closed ball of radius `6.7 r̂`.
-/

public section

open Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

/-- The cutoff in Section 8. -/
@[expose] noncomputable def faceRamp (F : Set (Vec d × ℝ)) (z : Vec d) (r : ℝ)
    (x : Vec d) : ℝ :=
  max (1 - (2 / r) * (quotientDistSet F (closedEBall z (6 * r)) x).toReal) 0

private theorem quotientDistSet_ne_top (F : Set (Vec d × ℝ)) {G : Set (Vec d)}
    (hG : G.Nonempty) (x : Vec d) : quotientDistSet F G x ≠ ∞ := by
  obtain ⟨y, hy⟩ := hG
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le y hy)

private theorem closedEBall_center (z : Vec d) {r : ℝ} (hr : 0 ≤ r) : z ∈ closedEBall z r := by
  change vecEuclideanNorm (z - z) ≤ r
  rwa [sub_self, (vecEuclideanNorm_eq_zero_iff.mpr rfl : vecEuclideanNorm (0 : Vec d) = 0)]

private theorem closedEBall_isClosed (z : Vec d) (r : ℝ) : IsClosed (closedEBall z r) :=
  isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

/-- Values and Euclidean Lipschitz bound of the ramp. -/
theorem faceRamp_bounds (F : Set (Vec d × ℝ)) (hF : IsLocallyFiniteBalls F)
    (z : Vec d) {r : ℝ} (hr : 0 < r) :
    (∀ x, 0 ≤ faceRamp F z r x ∧ faceRamp F z r x ≤ 1) ∧
      ∀ x y, |faceRamp F z r x - faceRamp F z r y| ≤
        16 / (8 * r) * vecEuclideanNorm (x - y) := by
  have hM : 0 ≤ 2 / r := by positivity
  refine ⟨fun x => ⟨le_max_right _ _, max_le (sub_le_self _ (mul_nonneg hM ENNReal.toReal_nonneg)) zero_le_one⟩, ?_⟩
  let G := closedEBall z (6 * r)
  let D (x : Vec d) := (quotientDistSet F G x).toReal
  have hG : G.Nonempty := ⟨z, closedEBall_center z (by positivity)⟩
  have hLip (x y : Vec d) : D x ≤ D y + vecEuclideanNorm (x - y) := by
    have h := (quotientDist_lipschitz_constant F hF G (closedEBall_isClosed _ _) hG).1 x y
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨quotientDistSet_ne_top F hG y, ENNReal.ofReal_ne_top⟩) h
    rwa [ENNReal.toReal_add (quotientDistSet_ne_top F hG y) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (vecEuclideanNorm_nonneg _)] at ht
  intro x y
  have hD : |D x - D y| ≤ vecEuclideanNorm (x - y) := by
    apply abs_le.mpr
    have h₁ := hLip x y
    have h₂ := hLip y x
    rw [vecEuclideanNorm_sub_comm y x] at h₂
    constructor <;> linarith only [h₁, h₂]
  change |max (1 - (2 / r) * D x) 0 - max (1 - (2 / r) * D y) 0| ≤ _
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1 - (2 / r) * D x - (1 - (2 / r) * D y) = (2 / r) * (D y - D x) by ring,
    abs_mul, abs_of_nonneg hM, abs_sub_comm, show 16 / (8 * r) = 2 / r by ring]
  exact mul_le_mul_of_nonneg_left hD hM

/-- The ramp is one on the core ball. -/
theorem faceRamp_eq_one (F : Set (Vec d × ℝ)) (z : Vec d) {r : ℝ}
    {x : Vec d} (hx : x ∈ closedEBall z (6 * r)) : faceRamp F z r x = 1 := by
  have hz : quotientDistBalls F x x = 0 := by
    refine le_antisymm ?_ (quotientDistBalls_nonneg F x x)
    exact (quotientDistBalls_le_paidLength F (P := [x]) ⟨rfl, rfl⟩).trans (by rfl)
  have hD : quotientDistSet F (closedEBall z (6 * r)) x = 0 := by
    apply le_antisymm _ bot_le
    change (⨅ y ∈ closedEBall z (6 * r), ENNReal.ofReal (quotientDistBalls F x y)) ≤ 0
    simpa only [hz, ENNReal.ofReal_zero] using
      (iInf₂_le x hx : (⨅ y ∈ closedEBall z (6 * r), ENNReal.ofReal (quotientDistBalls F x y)) ≤ _)
  simp only [faceRamp, hD, ENNReal.toReal_zero, mul_zero, sub_zero, max_eq_left zero_le_one]

/-- A distance lower bound of half the nominal ramp radius forces the ramp to vanish. -/
theorem faceRamp_eq_zero_of_le (F : Set (Vec d × ℝ)) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {x : Vec d} (hx : ENNReal.ofReal (r / 2) ≤ quotientDistSet F (closedEBall z (6 * r)) x) :
    faceRamp F z r x = 0 := by
  have hG := Set.nonempty_of_mem (closedEBall_center z (by positivity : 0 ≤ 6 * r))
  have ht := ENNReal.toReal_mono (quotientDistSet_ne_top F hG x) hx
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 2)] at ht
  apply max_eq_right
  have h : 1 ≤ (2 / r) * (quotientDistSet F (closedEBall z (6 * r)) x).toReal := calc
    1 = (2 / r) * (r / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  exact sub_nonpos.mpr h

/-- Collapsing the lower-generation sampling balls makes the ramp constant on each of them. -/
theorem faceRamp_constant_on_ball (F : Set (Vec d × ℝ)) (hF : IsLocallyFiniteBalls F)
    (z : Vec d) {r : ℝ} (hr : 0 < r) {B : Vec d × ℝ} (hB : B ∈ F) :
    ∀ x ∈ closedEBall B.1 B.2, ∀ y ∈ closedEBall B.1 B.2, faceRamp F z r x = faceRamp F z r y := by
  intro x hx y hy
  have hG := Set.nonempty_of_mem (closedEBall_center z (by positivity : 0 ≤ 6 * r))
  rw [faceRamp, faceRamp,
    (quotientDist_lipschitz_constant F hF _ (closedEBall_isClosed _ _) hG).2 B hB x hx y hy]

/-- The paid-length bound in `l.quotient`(b) gives the `6.7 r̂` support radius. -/
theorem faceRamp_tsupport_subset {L : Set (LBall d)} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (hR : meetingRadius (ballsOfList L) (univ : Set (Vec d)) ≤ ENNReal.ofReal (0.07 * r))
    (hpaid : ∀ x y (P : List (Vec d)), IsPolygonPath x y P →
      10 * meetingRadius (ballsOfList L) univ ≤ ENNReal.ofReal (vecEuclideanNorm (x - y)) →
      0.76 * vecEuclideanNorm (x - y) ≤ paidLength (ballsOfList L) P) :
    tsupport (faceRamp (ballsOfList L) z r) ⊆ closedEBall z (6.7 * r) := by
  apply closure_minimal _ (closedEBall_isClosed _ _)
  intro x hx
  by_contra h
  have hxz : 6.7 * r < vecEuclideanNorm (x - z) := lt_of_not_ge h
  apply hx
  apply faceRamp_eq_zero_of_le _ _ hr
  apply le_iInf₂
  intro y hy
  change vecEuclideanNorm (y - z) ≤ 6 * r at hy
  have hxy : 0.7 * r ≤ vecEuclideanNorm (x - y) := by
    have he : x - z = (x - y) + (y - z) := by abel
    have ht := vecEuclideanNorm_add_le (x - y) (y - z)
    rw [← he] at ht
    linarith only [hxz, hy, ht]
  apply ENNReal.ofReal_le_ofReal
  apply le_quotientDistBalls
  intro P hP
  have hthreshold : 10 * meetingRadius (ballsOfList L) univ ≤
      ENNReal.ofReal (vecEuclideanNorm (x - y)) := calc
    _ ≤ 10 * ENNReal.ofReal (0.07 * r) := mul_le_mul_right hR _
    _ = ENNReal.ofReal (0.7 * r) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hxy
  have hP' := hpaid x y P hP hthreshold
  linarith only [hxy, hP', hr]

end IsotropicDrift.Foundations.FacesCore
