/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Compatibility of small perturbations at two Lebesgue exponents

Section 4 of an earlier version, proof step `e.annular.8`.
A higher-exponent fixed point, carried into the energy space by the
inclusion, agrees with the energy solution by contraction uniqueness.
-/

public section
open scoped NNReal

namespace IsotropicDrift.Foundations.Clearing

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem contractingWith_half (T : X →L[ℝ] X) (b : X) (hT : ‖T‖ ≤ 1 / 2) :
    ContractingWith (1 / 2 : ℝ≥0) (fun x : X => b + T x) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_add_left, dist_eq_norm, ← map_sub, dist_eq_norm]
  exact (T.le_opNorm (x - y)).trans (by
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact mul_le_mul_of_nonneg_right hT (norm_nonneg _))

/-- If a perturbation has norm at most one half on both spaces and
commutes with the inclusion, the energy solution has a higher-exponent
representative with an absorbed norm bound. -/
theorem exists_lift_of_compatible_contractions [CompleteSpace X]
    (J : X →L[ℝ] Y) (T : X →L[ℝ] X) (S : Y →L[ℝ] Y)
    (hT : ‖T‖ ≤ 1 / 2) (hS : ‖S‖ ≤ 1 / 2) (hcomm : J.comp T = S.comp J)
    (b : X) (y : Y) (hy : y = J b + S y) :
    ∃ x : X, J x = y ∧ ‖x‖ ≤ 2 * ‖b‖ := by
  let f := fun x : X => b + T x
  have hf : ContractingWith (1 / 2 : ℝ≥0) f := contractingWith_half T b hT
  let x := hf.fixedPoint f
  have hx : f x = x := hf.fixedPoint_isFixedPt
  have hS' := contractingWith_half S (J b) hS
  have hJ : (fun z => J b + S z) (J x) = J x := by
    change J b + S (J x) = J x
    rw [← show J (T x) = S (J x) from DFunLike.congr_fun hcomm x, ← map_add]
    exact congrArg J hx
  refine ⟨x, hS'.fixedPoint_unique' hJ hy.symm, ?_⟩
  have hnorm : ‖x‖ ≤ ‖b‖ + (1 / 2) * ‖x‖ := by
    calc
      ‖x‖ = ‖b + T x‖ := congrArg norm hx.symm
      _ ≤ ‖b‖ + ‖T x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right ((T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) _
  linarith only [hnorm]

end IsotropicDrift.Foundations.Clearing
