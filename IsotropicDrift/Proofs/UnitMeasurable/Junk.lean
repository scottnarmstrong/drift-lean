/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughDrift.Adjoint
import PDEFoundation.Sobolev.H1.Mean

/-!
# The trivial problem on a fixed ball (Section 13)

At parameters where there is no group, the solve on the unit ball is run with the data
`a = 1`, `F = 0` (identity coefficient, no drift), so that the solve is defined for every
parameter.
-/

public section

open PDE MeasureTheory Set
open IsotropicDrift.Foundations.RoughDrift
open scoped ENNReal

namespace IsotropicDrift.Proofs.UnitMeasurable

variable {d : ℕ}

theorem matVecMul_one_apply (ξ : Vec d) : matVecMul (1 : Mat d) ξ = ξ := by
  funext i
  simp [matVecMul, Matrix.one_apply]

theorem isBoundedCoercive_one (U : Set (Vec d)) : IsBoundedCoercive (fun _ : Vec d => (1 : Mat d)) U 1 1 where
  meas i j := aestronglyMeasurable_const
  bound_nonneg := zero_le_one
  bound := Filter.Eventually.of_forall fun x ξ => by
    rw [matVecMul_one_apply, one_mul]
  coercive := Filter.Eventually.of_forall fun x ξ => by
    rw [matVecMul_one_apply, one_mul]
    rfl

theorem memDriftLpOn_zero (U : Set (Vec d)) : MemDriftLpOn U (fun _ : Vec d => (0 : Vec d)) := by
  refine ⟨aestronglyMeasurable_const, ?_⟩
  have h0 : vecEuclideanNorm (0 : Vec d) = 0 := by
    simp [vecEuclideanNorm, vecNormSq, vecDot]
  simp only [h0]
  exact MemLp.zero

/-- A solution of the trivial problem on a bounded open set, with unit trace. -/
theorem exists_trivial_solution (hd : 3 ≤ d) {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) :
    ∃ u : H1Function U,
      (∃ w : H10Function U, (∀ᵐ x ∂(volume.restrict U), u.toFun x - 1 = w.toFun x) ∧
        ∀ᵐ x ∂(volume.restrict U), u.grad x = w.grad x) ∧
      IsWeakAdjointSol (fun _ : Vec d => (1 : Mat d)) (fun _ : Vec d => (0 : Vec d)) U u := by
  have : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  obtain ⟨u, ⟨v, hv⟩, hu⟩ := exists_weakAdjointSol hd hU hUb one_pos (isBoundedCoercive_one U)
    (memDriftLpOn_zero U) (H1Function.const (U := U) 1) (memLp_const (1 : ℝ))
  refine ⟨u, ⟨v, ?_, ?_⟩, hu⟩
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [hv]
    change 1 + v.toFun x - 1 = v.toFun x
    ring
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [hv]
    change 0 + v.grad x = v.grad x
    rw [zero_add]

end IsotropicDrift.Proofs.UnitMeasurable

end
