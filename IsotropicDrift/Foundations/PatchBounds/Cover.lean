/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# A dimensional covering of the lift annulus

The balls `B_{R/200}(y)`, `y ∈ A`, of Section 11: finitely many of them, in a number
depending only on the dimension, cover `A = clearA`, and their `1.05` dilates lie in `A⁺`.
-/

public section

open Set

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE

/-- The cover of the annulus `A` by balls of radius `R/200` whose `1.05` dilates lie in `A⁺`
(Section 11). -/
theorem patch_annulus_cover (d : ℕ) :
    ∃ N : ℕ, ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∃ z : Fin N → Vec d,
        clearA c R ⊆ ⋃ j, eBall (z j) (R / 200) ∧
        ∀ j, eBall (z j) (1.05 * (R / 200)) ⊆ clearAplus c R := by
  classical
  let U : Set (Vec d) := {x | 1.10 ≤ vecEuclideanNorm (x - 0) ∧ vecEuclideanNorm (x - 0) ≤ 1.60}
  have hcont : Continuous (fun x : Vec d => vecEuclideanNorm (x - 0)) :=
    continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  have hUclosed : IsClosed U :=
    (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hUbound : Bornology.IsBounded U :=
    (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := 1.60)).subset fun x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_vecEuclideanNorm _).trans hx.2
  have hU : IsCompact U := Metric.isCompact_of_isClosed_isBounded hUclosed hUbound
  let B (y : U) := eBall y.val (1 / 200)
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
    have hy : vecEuclideanNorm (y - 0) = vecEuclideanNorm (x - c) / R := by
      rw [sub_zero, show y = R⁻¹ • (x - c) from rfl, vecEuclideanNorm_smul,
        abs_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]
    have hyU : y ∈ U := by
      change 1.10 ≤ vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) ≤ 1.60
      rw [hy]
      exact ⟨(le_div_iff₀ hR).mpr hx.1.le, (div_le_iff₀ hR).mpr hx.2.le⟩
    obtain ⟨w, hw, hyB⟩ := mem_iUnion₂.mp (hs hyU)
    let j := e ⟨w, hw⟩
    refine mem_iUnion.mpr ⟨j, ?_⟩
    have hz : z j = c + R • w.val := by simp only [z, j, Equiv.symm_apply_apply]
    have hxy : x - z j = R • (y - w.val) := by
      rw [hz, smul_sub, show R • y = x - c from smul_inv_smul₀ hR.ne' _]
      exact sub_add_eq_sub_sub _ _ _
    change vecEuclideanNorm (x - z j) < R / 200
    rw [hxy, vecEuclideanNorm_smul, abs_of_pos hR, show R / 200 = R * (1 / 200) by ring]
    exact mul_lt_mul_of_pos_left (show vecEuclideanNorm (y - w.val) < 1 / 200 from hyB) hR
  · intro j x hx
    change vecEuclideanNorm (x - z j) < 1.05 * (R / 200) at hx
    change 1.08 * R < vecEuclideanNorm (x - c) ∧ vecEuclideanNorm (x - c) < 1.62 * R
    have hzc : z j - c = R • (e.symm j).val.val := add_sub_cancel_left _ _
    have hz := (e.symm j).val.property
    change 1.10 ≤ vecEuclideanNorm ((e.symm j).val.val - 0) ∧
      vecEuclideanNorm ((e.symm j).val.val - 0) ≤ 1.60 at hz
    rw [sub_zero] at hz
    have hn : vecEuclideanNorm (z j - c) = R * vecEuclideanNorm (e.symm j).val.val := by
      rw [hzc, vecEuclideanNorm_smul, abs_of_pos hR]
    have hlo : 1.10 * R ≤ vecEuclideanNorm (z j - c) := by
      rw [hn, mul_comm (1.10 : ℝ)]
      exact mul_le_mul_of_nonneg_left hz.1 hR.le
    have hhi : vecEuclideanNorm (z j - c) ≤ 1.60 * R := by
      rw [hn, mul_comm (1.60 : ℝ)]
      exact mul_le_mul_of_nonneg_left hz.2 hR.le
    have h1 := euclidean_dist_triangle x (z j) c
    have h2 := euclidean_dist_triangle (z j) x c
    have hsymm : vecEuclideanNorm (z j - x) = vecEuclideanNorm (x - z j) := by
      rw [← neg_sub, vecEuclideanNorm_neg]
    rw [hsymm] at h2
    exact ⟨by linarith only [h2, hx, hlo, hR], by linarith only [h1, hx, hhi, hR]⟩

end IsotropicDrift.Foundations.PatchBounds
