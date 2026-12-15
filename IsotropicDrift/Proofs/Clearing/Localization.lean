/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Roots
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Tactic.Linarith

/-! # Localizing the retained obstacle to finitely many balls -/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d n : ℕ} {p : ConstructionParams d} {Bs : Set (Label d)}

theorem closedEBall_eq_euclideanClosedBall {x : Vec d} {r : ℝ} (hr : 0 ≤ r) :
    closedEBall x r = euclideanClosedBall x r := by
  ext y
  exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm

theorem clearing_closure_eBall {x : Vec d} {r : ℝ} (hr : 0 < r) :
    closure (eBall x r) = euclideanClosedBall x r := by
  let B : LBall d := ⟨⟨x, r, 0⟩, x, r⟩
  calc
    closure (eBall x r) = closedEBall x r := closure_ball_eq_closedEBall (B := B) hr
    _ = euclideanClosedBall x r := closedEBall_eq_euclideanClosedBall hr.le

/-- Every fixed dilation of the retained balls is locally finite (Section 8). -/
theorem locallyFinite_retainedLabels_dilated (hd : 3 ≤ d)
    (hBs : IsFixedObstacleBalls p n Bs)
    (hsep : 100 * (cRad d * cAttach d) ≤ p.K.rSep)
    (hm : 100 ≤ p.K.tau p.α * p.S.mBase)
    (hg : 0 < gHole p.S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    LocallyFinite (fun β : Bs => eBall β.val.center (θ * β.val.radius)) := by
  obtain ⟨H, hH, A, t, L, hA, _, hL, ht, ht', rfl⟩ := hBs
  let J := obstacleBalls t L
  let M := cAttach d * (gammaStar p.S * p.S.r n)
  have hinj := (fixed_local_attachment_data hd hH hL hA ht ht' hsep hm hg hgs).2.2.1.1
  have hbound (B : J) :
      B.val.label ∈ H ∧ B.val.radius ≤ M ∧ vecEuclideanNorm (B.val.center - B.val.label.center) ≤ M := by
    obtain ⟨hβ, _, hr, hc⟩ := retained_member_bounds hd hH hL hA ht ht' B.property
    have hβr := label_radius_le_stage_mul p.S hH hβ
    have hscale := (stage_radius_strictMono p.S).monotone (hH.1.1 _ hβ).2.2
    have hγ := (gammaStar_pos p.S).le
    have hC := zero_le_one.trans (one_le_cAttach d)
    have hM : (cRad d * cAttach d) * B.val.label.radius ≤ M := by
      rw [mul_comm (cRad d), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hβr.trans (mul_le_mul_of_nonneg_left hscale hγ)) hC
    exact ⟨hβ, hr.trans hM, hc.trans hM⟩
  let f : J → retainedLabels t L := fun B => ⟨B.val.toLabel, ⟨B.val, B.property, rfl⟩⟩
  apply LocallyFinite.of_comp_surjective (g := f)
  · rintro ⟨_, ⟨B, hB, rfl⟩⟩
    exact ⟨⟨B, hB⟩, rfl⟩
  · intro x
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
    let W := Metric.closedBall x (M + θ * M + 1)
    apply (hH.1.2 W Metric.isBounded_closedBall).of_injOn (f := fun B : J => B.val.label)
    · rintro B ⟨y, hyB, hyx⟩
      obtain ⟨hβ, hr, hc⟩ := hbound B
      refine ⟨hβ, Metric.mem_closedBall.mpr ?_⟩
      have hr' : ‖B.val.center - y‖ ≤ θ * M := by
        apply (norm_le_vecEuclideanNorm _).trans
        rw [vecEuclideanNorm_sub_comm B.val.center]
        exact (show vecEuclideanNorm (y - B.val.center) < θ * B.val.radius from hyB).le.trans
          (mul_le_mul_of_nonneg_left hr hθ)
      have hc' : ‖B.val.label.center - B.val.center‖ ≤ M :=
        (norm_le_vecEuclideanNorm _).trans ((vecEuclideanNorm_sub_comm _ _).symm ▸ hc)
      rw [Metric.mem_ball, dist_eq_norm] at hyx
      rw [dist_eq_norm]
      have h₁ := norm_add_le (B.val.label.center - B.val.center) (B.val.center - x)
      have h₂ := norm_add_le (B.val.center - y) (y - x)
      rw [sub_add_sub_cancel] at h₁ h₂
      linarith only [h₁, h₂, hc', hr', hyx]
    · exact fun B _ D _ he => Subtype.ext (hinj B.property D.property he)

/-- The closure of a locally finite union of positive-radius balls is their
closed-ball union. -/
theorem obstacleSet_eq_iUnion_closedBall
    (hloc : LocallyFinite (fun β : Bs => eBall β.val.center β.val.radius))
    (hpos : ∀ β ∈ Bs, 0 < β.radius) :
    obstacleSet Bs = ⋃ β : Bs, euclideanClosedBall β.val.center β.val.radius := by
  unfold obstacleSet ballsSet
  rw [← iUnion_subtype (· ∈ Bs) (fun β => eBall β.val.center β.val.radius), hloc.closure_iUnion]
  exact iUnion_congr fun β => clearing_closure_eBall (hpos β.val β.property)

/-- The closed doubles meeting a compact set give a finite list for
the current removal recursion (Section 8). -/
theorem finite_closedDoubles_inter_compact {W : Set (Vec d)}
    (hW : IsCompact W)
    (hloc : LocallyFinite (fun β : Bs => eBall β.val.center (2 * β.val.radius)))
    (hpos : ∀ β ∈ Bs, 0 < β.radius) :
    {β : Bs | (euclideanClosedBall β.val.center (2 * β.val.radius) ∩ W).Nonempty}.Finite := by
  have hl := hloc.closure
  have he (β : Bs) : closure (eBall β.val.center (2 * β.val.radius)) =
      euclideanClosedBall β.val.center (2 * β.val.radius) :=
    clearing_closure_eBall (mul_pos (by norm_num) (hpos β.val β.property))
  simpa only [he] using hl.finite_nonempty_inter_compact hW

end IsotropicDrift.Construction
