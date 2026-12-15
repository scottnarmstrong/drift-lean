/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import Mathlib.Topology.LocallyFinite
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.FixedObstacle.Steps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geometry bounds for retained balls before uniqueness
-/

public section

open PDE Set
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
variable {n : ℕ} {H : Set (Label d)} {A t : ℝ} {L : Set (LBall d)}

theorem retained_member_bounds (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H)
    (hL : IsRescaledList H A L) (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    {B : LBall d} (hB : B ∈ obstacleBalls t L) :
    B.label ∈ H ∧ 1.05 * B.label.radius ≤ B.radius ∧
      B.radius ≤ (cRad d * cAttach d) * B.label.radius ∧
      vecEuclideanNorm (B.center - B.label.center) ≤ (cRad d * cAttach d) * B.label.radius := by
  obtain ⟨Q, hQ, rfl⟩ := hB
  obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n (list_generation_le hH hL) Q).mp hQ
  obtain ⟨hcH, hcmin, hcmax, hcdist⟩ := hL.2 c hc
  have hβpos := (hH.1.1 _ hcH).1
  have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
  obtain ⟨hmin, hmax, hdist, _⟩ := outcome_bounds hd (hβpos.trans_le hcmin) ht ht' ho
  rw [ho.1]
  refine ⟨hcH, (mul_le_mul_of_nonneg_left hcmin (by norm_num)).trans hmin, ?_, ?_⟩
  · calc
      Q.ball.radius ≤ (12 ^ d + 3) * c.radius := hmax
      _ ≤ (12 ^ d + 3) * ((2 * cAttach d) * c.label.radius) :=
        mul_le_mul_of_nonneg_left (hcmax.trans (mul_le_mul_of_nonneg_right hA hβpos.le))
          (by positivity)
      _ = _ := by unfold cRad; ring
  · have hreach := norm_sub_le_path Q.ball.center c.center c.label.center
    calc
      _ ≤ vecEuclideanNorm (Q.ball.center - c.center) +
          vecEuclideanNorm (c.center - c.label.center) := hreach
      _ ≤ 12 ^ d * (A * c.label.radius) + A * c.label.radius :=
        add_le_add (hdist.le.trans (mul_le_mul_of_nonneg_left hcmax hp)) hcdist
      _ = (12 ^ d + 1) * (A * c.label.radius) := by ring
      _ ≤ (12 ^ d + 3) * ((2 * cAttach d) * c.label.radius) :=
        mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right hA hβpos.le)
          ((vecEuclideanNorm_nonneg _).trans hcdist) (by positivity)
      _ = _ := by unfold cRad; ring

theorem retained_member_pos {t : ℝ} {L : Set (LBall d)} {B : LBall d}
    (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
    (ht : 1.05 ≤ t) (ht' : t ≤ 2.50) (hB : B ∈ obstacleBalls t L) :
    0 < B.radius := by
  obtain ⟨Q, hQ, rfl⟩ := hB
  obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n (list_generation_le hH hL) Q).mp hQ
  have hρ := list_radius_pos hH hL hc
  exact (mul_pos (by norm_num) hρ).trans_le (outcome_bounds hd hρ ht ht' ho).1

theorem retained_radius_gap (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H)
    (hL : IsRescaledList H A L) (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hm : 100 ≤ K.tau α * S.mBase) {B D : LBall d} (hB : B ∈ obstacleBalls t L)
    (hD : D ∈ obstacleBalls t L) (hgen : B.label.generation < D.label.generation) :
    B.radius ≤ gHole S * D.radius := by
  obtain ⟨hBH, _, hBr, _⟩ := retained_member_bounds hd hH hL hA ht ht' hB
  obtain ⟨hDH, hDr, _, _⟩ := retained_member_bounds hd hH hL hA ht ht' hD
  have hγ := (gammaStar_pos S).le
  have hD₀ := (hH.1.1 _ hDH).1
  have hC : 0 ≤ cRad d * cAttach d :=
    mul_nonneg (cRad_pos d).le ((by norm_num : (0 : ℝ) ≤ 1).trans (one_le_cAttach d))
  have hDmin : D.label.radius ≤ D.radius :=
    (le_mul_of_one_le_left hD₀.le (by norm_num)).trans hDr
  calc
    _ ≤ _ := hBr
    _ ≤ (cRad d * cAttach d) * (gammaStar S * D.label.radius) :=
      mul_le_mul_of_nonneg_left (label_radius_le_gammaStar_mul S hH hm hBH hDH hgen) hC
    _ = ((cRad d * cAttach d) * gammaStar S) * D.label.radius := (mul_assoc ..).symm
    _ ≤ ((cRad d * cAttach d) * gammaStar S) * D.radius :=
      mul_le_mul_of_nonneg_left hDmin (mul_nonneg hC hγ)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (hD₀.le.trans hDmin)
      unfold gHole
      rw [mul_assoc 2]
      have hmul := mul_nonneg hC hγ
      nlinarith only [hmul]

theorem retained_centers_separated (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H)
    (hL : IsRescaledList H A L) (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) {B D : LBall d}
    (hB : B ∈ obstacleBalls t L) (hD : D ∈ obstacleBalls t L)
    (hne : B.label ≠ D.label) (hgen : B.label.generation = D.label.generation) :
    99 * (B.radius + D.radius) ≤ vecEuclideanNorm (B.center - D.center) := by
  obtain ⟨hBH, _, hBr, hBc⟩ := retained_member_bounds hd hH hL hA ht ht' hB
  obtain ⟨hDH, _, hDr, hDc⟩ := retained_member_bounds hd hH hL hA ht ht' hD
  have hlabelpos := add_pos (hH.1.1 _ hBH).1 (hH.1.1 _ hDH).1
  have h := (mul_le_mul_of_nonneg_right hsep hlabelpos.le).trans
    (hH.2.1 _ hBH _ hDH hne hgen)
  have h₁ := norm_sub_le_path B.label.center B.center D.label.center
  have h₂ := norm_sub_le_path B.center D.center D.label.center
  rw [vecEuclideanNorm_sub_comm B.label.center B.center] at h₁
  linarith only [h, h₁, h₂, hBr, hDr, hBc, hDc,
    show (100 : ℝ) * (cRad d * cAttach d) * (B.label.radius + D.label.radius) =
      100 * ((cRad d * cAttach d) * B.label.radius + (cRad d * cAttach d) * D.label.radius) by ring]

theorem locallyFinite_retained_of_injOn (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H)
    (hL : IsRescaledList H A L) (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    {Bs : Set (LBall d)} (hBs : Bs ⊆ obstacleBalls t L) (hinj : Set.InjOn LBall.label Bs) :
    LocallyFinite fun B : Bs => B.val.ball := by
  intro x
  let M := cAttach d * (gammaStar S * S.r n)
  have hbound {B : LBall d} (hB : B ∈ Bs) :
      B.label ∈ H ∧ B.radius ≤ M ∧ vecEuclideanNorm (B.center - B.label.center) ≤ M := by
    obtain ⟨hβ, _, hr, hc⟩ := retained_member_bounds hd hH hL hA ht ht' (hBs hB)
    have hβr := label_radius_le_stage_mul S hH hβ
    have hβn := (hH.1.1 _ hβ).2.2
    have hscale := (stage_radius_strictMono S).monotone hβn
    have hγ := (gammaStar_pos S).le
    have hC := zero_le_one.trans (one_le_cAttach d)
    have hM : (cRad d * cAttach d) * B.label.radius ≤ M := by
      rw [mul_comm (cRad d), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hβr.trans (mul_le_mul_of_nonneg_left hscale hγ)) hC
    exact ⟨hβ, hr.trans hM, hc.trans hM⟩
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
  let W := Metric.closedBall x (2 * M + 1)
  have hfinite := hH.1.2 W Metric.isBounded_closedBall
  apply hfinite.of_injOn (f := fun B : Bs => B.val.label)
  · intro B hB
    obtain ⟨y, hyB, hyx⟩ := hB
    obtain ⟨hβ, hr, hc⟩ := hbound B.property
    refine ⟨hβ, Metric.mem_closedBall.mpr ?_⟩
    have hr' : ‖B.val.center - y‖ ≤ M := by
      apply (norm_le_vecEuclideanNorm _).trans
      rw [vecEuclideanNorm_sub_comm B.val.center]
      exact (show vecEuclideanNorm (y - B.val.center) < B.val.radius from hyB).le.trans hr
    have hc' : ‖B.val.label.center - B.val.center‖ ≤ M := by
      exact (norm_le_vecEuclideanNorm _).trans
        ((vecEuclideanNorm_sub_comm _ _).symm ▸ hc)
    have hy := Metric.mem_ball.mp hyx
    rw [dist_eq_norm] at hy ⊢
    have h₁ := norm_add_le (B.val.label.center - B.val.center) (B.val.center - x)
    have h₂ := norm_add_le (B.val.center - y) (y - x)
    rw [sub_add_sub_cancel] at h₁ h₂
    linarith only [h₁, h₂, hc', hr', hy]
  · exact fun B _ D _ he => Subtype.ext (hinj B.property D.property he)

end IsotropicDrift.Construction
