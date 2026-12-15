/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.VecAverage
import IsotropicDrift.Foundations.CoarseGrainedPerm.OrthoEquiv

/-!
# The weight families of the substep tests under a motion (Section 11)

`isGreenWeight_move`: if `a` is a family of *Green differences* at `z`, then `O a(· )` (re-indexed by
the lattice action of the motion) is one at the moved site (Section 11).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

variable {d : ℕ} (g : UpdCovMotion d) (p : ConstructionParams d)

namespace UpdCovMotion

theorem inSelector_T (n ν : ℕ) (z' xW : Vec d) :
    inSelector p n ν (g.T z') (g.T xW) ↔ inSelector p n ν z' xW := by
  unfold inSelector
  rw [← g.image_cube, ← g.image_eBall]
  exact Set.image_subset_image_iff g.T.injective

theorem avg_greenGrad_T (c : Vec d) (R s : ℝ) (x xW : Vec d) :
    (⨍ y in cube (g.T xW) s, greenGrad (g.T c) R (g.T x) y) =
      matVecMul g.O (⨍ y in cube xW s, greenGrad c R x y) := by
  rw [← g.image_cube, g.setAverage_image_vec, ← g.setAverage_matVecMul]
  have e : (fun y => greenGrad (g.T c) R (g.T x) (g.T y)) =
      fun y => matVecMul g.O (greenGrad c R x y) := funext fun y => g.greenGrad_T c R x y
  rw [e]

theorem mem_latticeNet_T {x₀ x : Vec d} {ϱ l : ℝ} (h : x ∈ latticeNet x₀ ϱ l) :
    g.T x ∈ latticeNet (g.T x₀) ϱ l := by
  obtain ⟨k, hk⟩ := h
  refine ⟨g.klat k, ?_⟩
  rw [hk, g.T_add_smul, g.latticePoint_klat]

/-- The Green-difference weights move with the motion. -/
theorem isGreenWeight_move (n ν : ℕ) (z : Fin d → ℤ) (a : (Fin d → ℤ) → Vec d)
    (h : IsGreenWeight p n ν z a) :
    IsGreenWeight p n ν (g.lat z) (fun k' => matVecMul g.O (a (g.klat.symm k'))) := by
  obtain ⟨z₀, z', x, h1, h2, h3, h4, hk⟩ := h
  refine ⟨g.lat z₀, g.lat z', g.T x, ?_, ?_, ?_, ?_, fun k' => ?_⟩
  · rw [g.latticePoint_lat, g.latticePoint_lat]
    exact (g.mem_cube_T _ _ _).mpr h1
  · rw [g.latticePoint_lat, g.latticePoint_lat, g.norm_T_sub]
    exact h2
  · rw [g.latticePoint_lat]
    exact g.mem_latticeNet_T h3
  · rw [g.latticePoint_lat]
    exact (g.mem_eBall_T).mpr h4
  · obtain ⟨k, rfl⟩ := g.klat.surjective k'
    obtain ⟨u, u', hau, hu1, hu2, hu3, hu4⟩ := hk k
    refine ⟨matVecMul g.O u, matVecMul g.O u', ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_,
      fun hs => ?_⟩
    · show matVecMul g.O (a (g.klat.symm (g.klat k))) = _
      rw [Equiv.symm_apply_apply, hau, g.matVecMul_O_sub]
    · rw [← g.cellCenter_T, g.latticePoint_lat, g.avg_greenGrad_T, ← hu1]
      rw [← g.cellCenter_T, g.latticePoint_lat] at hs
      exact (g.inSelector_T p n ν _ _).mp hs
    · rw [← g.cellCenter_T, g.latticePoint_lat, g.inSelector_T] at hs
      rw [hu2 hs, g.matVecMul_O_zero]
    · rw [← g.cellCenter_T, g.latticePoint_lat, g.avg_greenGrad_T, ← hu3]
      rw [← g.cellCenter_T, g.latticePoint_lat] at hs
      exact (g.inSelector_T p n ν _ _).mp hs
    · rw [← g.cellCenter_T, g.latticePoint_lat, g.inSelector_T] at hs
      rw [hu4 hs, g.matVecMul_O_zero]

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
