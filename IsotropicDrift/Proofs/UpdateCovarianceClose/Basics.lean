/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Kernel
public import IsotropicDrift.Construction.SubstepTest

/-!
# Motions, cubes, lattice sites and cells (Section 11)

The elementary actions of a motion `x ↦ O x + z` of Definition `d.local` used by the covariance of
the substep tests: cubes, the lattice sites of the cells `W = z + H k`, the nets `𝒩(x₀, ϱ)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

variable {d : ℕ} (g : UpdCovMotion d)

namespace UpdCovMotion

theorem coord_T (v : Vec d) (i : Fin d) :
    g.T v (g.perm i) = g.sgn i * v i + (g.z (g.perm i) : ℝ) := by
  rw [g.T_eq_add, Pi.add_apply, g.coord_O]
  rfl

/-- Cube membership is invariant under the motion. -/
theorem mem_cube_T (u v : Vec d) (s : ℝ) : g.T u ∈ cube (g.T v) s ↔ u ∈ cube v s := by
  simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo]
  refine (g.perm.surjective.forall (p := fun j =>
    g.T v j - s / 2 < g.T u j ∧ g.T u j < g.T v j + s / 2)).trans ?_
  refine forall_congr' fun i => ?_
  rw [g.coord_T, g.coord_T]
  rcases g.sgn_cases i with h | h
  · rw [h]
    exact ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
      fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩
  · rw [h]
    exact ⟨fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩,
      fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩⟩

theorem image_cube (x : Vec d) (s : ℝ) : g.T '' cube x s = cube (g.T x) s := by
  ext y
  obtain ⟨w, rfl⟩ := g.T.surjective y
  rw [g.mem_image_T.trans (by rfl : w ∈ cube x s ↔ w ∈ cube x s)]
  exact (g.mem_cube_T w x s).symm

theorem image_cube_subset {U : Set (Vec d)} {x : Vec d} {s : ℝ} :
    g.T '' cube x s ⊆ U ↔ cube x s ⊆ g.T ⁻¹' U := by
  exact Set.image_subset_iff

/-- The linear lattice action `k ↦ O k`. -/
noncomputable abbrev klat : (Fin d → ℤ) ≃ (Fin d → ℤ) := g.linear.lat

theorem latticePoint_klat (k : Fin d → ℤ) :
    latticePoint (g.klat k) = matVecMul g.O (latticePoint k) := by
  rw [g.linear.latticePoint_lat, g.linear_T]

/-- The cell centre moves with the motion (Section 11). -/
theorem cellCenter_T (p : ConstructionParams d) (n : ℕ) (z k : Fin d → ℤ) :
    g.T (cellCenter p n z k) = cellCenter p n (g.lat z) (g.klat k) := by
  unfold cellCenter
  rw [g.latticePoint_lat, g.latticePoint_klat, g.T_eq_add, g.T_eq_add, matVecMul_O_add,
    matVecMul_O_smul]
  abel

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
