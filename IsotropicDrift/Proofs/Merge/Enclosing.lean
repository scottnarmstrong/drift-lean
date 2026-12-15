/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Merge
import IsotropicDrift.Foundations.MinBall.Enclosing

/-!
# Geometry of enclosing balls

This module connects the construction's closed balls with the minimum enclosing ball theorem.
-/

public section

namespace IsotropicDrift.Construction

open Set

variable {d : ℕ}

theorem norm_sub_triangle (x y z : PDE.Vec d) :
    PDE.vecEuclideanNorm (x - z) ≤
      PDE.vecEuclideanNorm (x - y) + PDE.vecEuclideanNorm (y - z) := by
  rw [show x - z = (x - y) + (y - z) by abel]
  exact PDE.vecEuclideanNorm_add_le _ _

theorem closedEBall_isBounded (c : PDE.Vec d) (r : ℝ) :
    Bornology.IsBounded (closedEBall c r) :=
  (Metric.isBounded_closedBall (x := c) (r := r)).subset fun x hx =>
    Metric.mem_closedBall.mpr ((PDE.norm_le_vecEuclideanNorm (x - c)).trans hx)

theorem MBall.center_mem_carrier {ι : Type*} (B : MBall d ι) (hr : 0 ≤ B.radius) :
    B.center ∈ B.carrier := by
  change PDE.vecEuclideanNorm (B.center - B.center) ≤ B.radius
  rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
  exact hr

private theorem enclosing_radius_nonneg {E : Set (PDE.Vec d)} (hne : E.Nonempty)
    {c : PDE.Vec d} {r : ℝ} (h : E ⊆ closedEBall c r) : 0 ≤ r := by
  obtain ⟨x, hx⟩ := hne
  exact (PDE.vecEuclideanNorm_nonneg (x - c)).trans (h hx)

private theorem closedEBall_eq {c : PDE.Vec d} {r : ℝ} (hr : 0 ≤ r) :
    closedEBall c r = PDE.euclideanClosedBall c r := by
  ext x
  exact (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm

/-- "The closed ball of least radius" of a bounded nonempty set exists and is unique
(Section 13). -/
theorem minEnclosingBall_existsUnique (E : Set (PDE.Vec d)) (hne : E.Nonempty)
    (hbd : Bornology.IsBounded E) : ∃! q : PDE.Vec d × ℝ, IsMinEnclosingBall E q := by
  obtain ⟨q, hq, huniq⟩ := MinBall.exists_unique_minEnclosingBall hbd hne
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · rw [closedEBall_eq hq.1]
    exact hq.2.1
  · intro c r h
    have hr := enclosing_radius_nonneg hne h
    exact hq.2.2 (c, r) hr ((closedEBall_eq hr) ▸ h)
  · intro p hp
    have hr := enclosing_radius_nonneg hne hp.1
    exact huniq p ⟨hr, (closedEBall_eq hr) ▸ hp.1, fun z hz h =>
      hp.2 z.1 z.2 ((closedEBall_eq hz).symm ▸ h)⟩

end IsotropicDrift.Construction
