/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Proofs.Holes.ComponentTopology
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# A dimensional covering of the patch ball

The covering used in Section 11 consists of balls of radius
`0.03 R`, whose doubles lie inside `B_{1.8 R}`.
-/

public section

open Set
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

/-- The cover of Section 11 uses a number of balls depending only
on the dimension, fixed before the patch center and radius. -/
theorem patch_gradient_cover (d : ℕ) :
    ∃ N : ℕ, ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∃ z : Fin N → Vec d,
        closedEBall c (1.65 * R) ⊆ ⋃ j, eBall (z j) (0.03 * R) ∧
        ∀ j, eBall (z j) (2 * (0.03 * R)) ⊆ eBall c (1.8 * R) := by
  classical
  let U := closedEBall (0 : Vec d) 1.65
  have hUclosed : IsClosed U :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hUbound : Bornology.IsBounded U :=
    Metric.isBounded_closedBall.subset fun x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_vecEuclideanNorm _).trans (show vecEuclideanNorm (x - 0) ≤ 1.65 from hx)
  have hU : IsCompact U := Metric.isCompact_of_isClosed_isBounded hUclosed hUbound
  let B (y : U) := eBall y.val 0.03
  have hcover : U ⊆ ⋃ y : U, B y :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, eBall_center_mem (by norm_num)⟩
  obtain ⟨s, hs⟩ := hU.elim_finite_subcover B (fun _ => eBall_isOpen _ _) hcover
  let e := Fintype.equivFin ↥s
  refine ⟨Fintype.card ↥s, ?_⟩
  intro c R hR
  let z (j : Fin (Fintype.card ↥s)) : Vec d := c + R • (e.symm j).val.val
  refine ⟨z, ?_, ?_⟩
  · intro x hx
    let y := R⁻¹ • (x - c)
    have hy : y ∈ U := by
      change vecEuclideanNorm (y - 0) ≤ 1.65
      rw [sub_zero, show y = R⁻¹ • (x - c) from rfl, vecEuclideanNorm_smul,
        abs_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]
      exact (div_le_iff₀ hR).mpr hx
    obtain ⟨w, hw, hyB⟩ := mem_iUnion₂.mp (hs hy)
    let j := e ⟨w, hw⟩
    refine mem_iUnion.mpr ⟨j, ?_⟩
    have hz : z j = c + R • w.val := by simp only [z, j, Equiv.symm_apply_apply]
    have hxy : x - z j = R • (y - w.val) := by
      rw [hz, smul_sub, show R • y = x - c from smul_inv_smul₀ hR.ne' _]
      exact sub_add_eq_sub_sub _ _ _
    change vecEuclideanNorm (x - z j) < 0.03 * R
    rw [hxy, vecEuclideanNorm_smul, abs_of_pos hR]
    rw [mul_comm (0.03 : ℝ)]
    exact mul_lt_mul_of_pos_left (show vecEuclideanNorm (y - w.val) < 0.03 from hyB) hR
  · intro j x hx
    change vecEuclideanNorm (x - z j) < 2 * (0.03 * R) at hx
    change vecEuclideanNorm (x - c) < 1.8 * R
    have hzc : z j - c = R • (e.symm j).val.val := add_sub_cancel_left _ _
    have hz := (e.symm j).val.property
    change vecEuclideanNorm ((e.symm j).val.val - 0) ≤ 1.65 at hz
    rw [sub_zero] at hz
    have hzc' : vecEuclideanNorm (z j - c) ≤ 1.65 * R := by
      rw [hzc, vecEuclideanNorm_smul, abs_of_pos hR, mul_comm (1.65 : ℝ)]
      exact mul_le_mul_of_nonneg_left hz hR.le
    linarith only [euclidean_dist_triangle x (z j) c, hx, hzc', hR]

end IsotropicDrift.Foundations.PatchCore
