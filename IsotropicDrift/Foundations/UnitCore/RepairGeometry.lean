/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.GeomTopo.CapEuclid

/-!
# Geometry of padded repair conductors

The inclusions and separations in Section 13, allow a
small enlargement of the core and candidate conductors. This leaves an
interior collar for the trace tests in the paper.
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations.UnitCore

variable {d N J : ℕ}

private theorem norm_sub_triangle (a b c : Vec d) :
    vecEuclideanNorm (a - c) ≤ vecEuclideanNorm (a - b) + vecEuclideanNorm (b - c) := by
  rw [← sub_add_sub_cancel a b c]
  exact vecEuclideanNorm_add_le _ _

/-- Radial enlargement of a contained ball by a factor of at most 5/4. -/
theorem enlargement_subset_repairBall {z c : Vec d} {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hinc : euclideanClosedBall c t ⊆ euclideanClosedBall z R) :
    euclideanBall c (1.25 * t) ⊆ euclideanBall z (2 * R) := by
  intro x hx
  let w := c + (0.8 : ℝ) • (x - c)
  have hx' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hx
  have hwc : w - c = (0.8 : ℝ) • (x - c) := add_sub_cancel_left _ _
  have hxc : x - w = (0.25 : ℝ) • (w - c) := by
    ext i
    change x i - (c i + 0.8 * (x i - c i)) =
      0.25 * (c i + 0.8 * (x i - c i) - c i)
    ring
  have hw := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le ht.le).mpr
    (show vecEuclideanNorm (w - c) ≤ t from by
      rw [hwc, vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.8)]
      linarith only [hx'])
  have hz₁ := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp (hinc hw)
  have hz₂ := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp
    (hinc ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le ht.le).mpr (by
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact ht.le)))
  have hwt := norm_sub_triangle w z c
  rw [vecEuclideanNorm_sub_comm z c] at hwt
  have hxt := norm_sub_triangle x w z
  rw [hxc, vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.25)] at hxt
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos two_pos hR)).mpr
    (by linarith only [hz₁, hz₂, hwt, hxt, hR])

/-- If a core with an enlarged radius lies in its candidate, every point
outside the 1.01-enlarged candidate is at both distances used in the paper. -/
theorem observation_distances_of_core_in_candidate {x y z : Vec d} {b t : ℝ}
    (hb : 0 < b) (ht : 0 < t)
    (hinc : euclideanBall y b ⊆ euclideanClosedBall z t)
    (hx : x ∉ euclideanBall z (1.01 * t)) :
    b ≤ vecEuclideanNorm (x - y) ∧ 0.01 * t ≤ vecEuclideanNorm (x - y) := by
  have hx' : 1.01 * t ≤ vecEuclideanNorm (x - z) :=
    not_lt.mp fun h => hx ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr h)
  have hy := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le ht.le).mp
    (hinc (center_mem_euclideanBall _ hb))
  have ht' := norm_sub_triangle x y z
  refine ⟨not_lt.mp fun h => ?_, by linarith only [hx', hy, ht']⟩
  have hxx := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le ht.le).mp
    (hinc ((mem_euclideanBall_iff_vecEuclideanNorm_lt hb).mpr h))
  linarith only [hxx, hx', ht]

/-- An open ball of annular radius 0.16 about a point of the 3.5-sphere
stays in the printed (T3) annulus (Section 13). -/
theorem annular_harnack_ball_subset {c x : Vec d} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∈ euclideanSphere c (3.5 * ρ)) :
    euclideanBall x (2 * (0.08 * ρ)) ⊆
      euclideanClosedBall c (4 * ρ) \ euclideanBall c (2 * ρ) := by
  intro y hy
  have hx' := (mem_euclideanSphere_iff_norm (by positivity)).mp hx
  have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hy
  refine ⟨(mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr ?_, ?_⟩
  · have h := norm_sub_triangle y x c
    linarith only [hx', hy', h, hρ]
  · intro hyc
    have hc := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hyc
    have h := norm_sub_triangle x y c
    rw [vecEuclideanNorm_sub_comm x y] at h
    linarith only [hx', hy', hc, h, hρ]

/-- Core separation (Section 13) excludes every other closed
core from the 4-radius neighborhood of a given core. -/
theorem core_neighborhood_disjoint {y : Fin N → Vec d} {ρ : Fin N → ℝ}
    (hρ : ∀ i, 0 < ρ i)
    (hsep : ∀ i j, i ≠ j → 6 * (ρ i + ρ j) < vecEuclideanNorm (y i - y j))
    {i j : Fin N} (hij : i ≠ j) :
    Disjoint (euclideanClosedBall (y i) (4 * ρ i)) (euclideanClosedBall (y j) (3.5 * ρ j)) := by
  rw [disjoint_left]
  intro x hxi hxj
  have hi₀ := hρ i
  have hj₀ := hρ j
  have hi := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hxi
  have hj := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hxj
  have h := norm_sub_triangle (y i) x (y j)
  rw [vecEuclideanNorm_sub_comm (y i) x] at h
  linarith only [hi, hj, h, hρ i, hρ j, hsep i j hij]

/-- The padded radius 3.501 keeps the outer collar within radius 4 and
outside radius 2 of the original core, where (T3) bounds old balls. -/
theorem padded_core_collar_subset {c : Vec d} {ρ : ℝ} (hρ : 0 < ρ) :
    euclideanBall c (1.14 * (3.501 * ρ)) \ euclideanClosedBall c (3.501 * ρ) ⊆
      euclideanClosedBall c (4 * ρ) \ euclideanBall c (2 * ρ) := by
  intro x hx
  have h := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hx.1
  refine ⟨(mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
    (by linarith only [h, hρ]), fun hx₂ => hx.2 ?_⟩
  have h₂ := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hx₂
  exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
    (by linarith only [h₂, hρ])

end IsotropicDrift.Foundations.UnitCore
