/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.GeomGram.Radial
import IsotropicDrift.Proofs.FixedObstacle.Decision
import PDEFoundation.Ambient.HilbertVec
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Sphere equations on labelled balls
-/

public section

open PDE Set
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem closure_ball_eq_closedEBall {B : LBall d} (hB : 0 < B.radius) :
    closure B.ball = closedEBall B.center B.radius := by
  let e : Vec d ≃ₜ HilbertVec d := (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).symm
  have hdist (x y : Vec d) : dist (e x) (e y) = vecEuclideanNorm (x - y) := by
    rw [dist_eq_norm]
    exact (Vec.vecEuclideanNorm_eq_norm_toHilbertVec (x - y)).symm
  have hball : B.ball = e ⁻¹' Metric.ball (e B.center) B.radius := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, hdist]
    rfl
  have hclosed : closedEBall B.center B.radius =
      e ⁻¹' Metric.closedBall (e B.center) B.radius := by
    ext x
    simp only [mem_preimage, Metric.mem_closedBall, hdist]
    rfl
  rw [hball, hclosed, ← e.preimage_closure, closure_ball _ hB.ne']

theorem mem_ball_frontier_iff {B : LBall d} (hB : 0 < B.radius) {p : Vec d} :
    p ∈ frontier B.ball ↔ vecEuclideanNorm (p - B.center) = B.radius := by
  have hopen : IsOpen B.ball := isOpen_eBall _ _
  rw [frontier, hopen.interior_eq, closure_ball_eq_closedEBall hB]
  change (_ ≤ _ ∧ ¬ _ < _) ↔ _
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2), fun h => ⟨h.le, h.not_lt⟩⟩

theorem radialDir_eq_of_norm_eq {B : LBall d} {p : Vec d}
    (hp : vecEuclideanNorm (p - B.center) = B.radius) :
    Foundations.radialDir B.center p = B.radius⁻¹ • (p - B.center) := by
  rw [Foundations.radialDir, hp]

theorem norm_radialDir_of_norm_eq {B : LBall d} (hB : 0 < B.radius) {p : Vec d}
    (hp : vecEuclideanNorm (p - B.center) = B.radius) :
    vecEuclideanNorm (Foundations.radialDir B.center p) = 1 := by
  rw [radialDir_eq_of_norm_eq hp, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hB), hp,
    inv_mul_cancel₀ hB.ne']

/-- Expansion of a parent sphere through the base point `p`. -/
theorem add_norm_eq_radius_iff (B : LBall d) (hB : 0 < B.radius) {p : Vec d}
    (hp : vecEuclideanNorm (p - B.center) = B.radius) (y : Vec d) :
    vecEuclideanNorm (p + y - B.center) = B.radius ↔
      vecDot (Foundations.radialDir B.center p) y = -(vecNormSq y) / (2 * B.radius) := by
  rw [← sq_eq_sq₀ (vecEuclideanNorm_nonneg _) hB.le,
    Foundations.vecEuclideanNorm_add_sub_center_sq, hp, vecDot_comm y, vecEuclideanNorm_sq]
  constructor <;> intro h
  · field_simp
    linarith only [h]
  · field_simp at h
    linarith only [h]

end IsotropicDrift.Construction
