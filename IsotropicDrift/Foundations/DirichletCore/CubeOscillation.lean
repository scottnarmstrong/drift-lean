/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Cube
public import PDEFoundation.Sobolev.H1.VectorMeanRestriction
import IsotropicDrift.Foundations.PoincareForms.Wirtinger
import PDEFoundation.Measure.LpPower
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Oscillation of the Poisson gradient on one retained cube

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

/-- The coordinatewise current mean agrees with the Bochner mean used in
ConstitutiveConcl, for a square-integrable current on a finite-volume set. -/
theorem vectorIntegralAverage_eq_setAverage {S : Set (Vec d)} (hS : volume S ≠ ⊤)
    {J : Vec d → Vec d} (hJ : MemVectorL2On S J) :
    vectorIntegralAverage S J = ⨍ x in S, J x := by
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  have hJ' : MemLp J 2 (volume.restrict S) := memLp_pi_iff.mpr hJ
  have hInt := hJ'.integrable (by norm_num)
  ext i
  rw [vectorIntegralAverage_apply, setAverage_eq]
  change integralAverage S (fun x => J x i) =
    (volume.real S)⁻¹ * (∫ x in S, J x) i
  have he :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integral_comp_comm hInt
  change (∫ x in S, J x i) = (∫ x in S, J x) i at he
  unfold integralAverage
  rw [he]
  rfl

private theorem square_oscillation_one (z : Vec d) {l : ℝ} (hl : 0 < l)
    (u : H1Function (cube z l)) :
    (∫ x in cube z l, (u.toFun x - integralAverage (cube z l) u.toFun) ^ 2) ≤
      ((2 : ℝ) ^ d * (Real.sqrt d * l)) ^ 2 * ∫ x in cube z l, vecNormSq (u.grad x) := by
  have hBase := PoincareForms.poincareWirtinger_cube (p := 2) (by norm_num) z hl
  rw [ENNReal.ofReal_ofNat (n := 2)] at hBase
  have h := hBase u.toW1pFunction
  rw [H1Function.toW1pFunction_toFun, H1Function.toW1pFunction_grad] at h
  let : IsFiniteMeasure (volume.restrict (cube z l)) :=
    isFiniteMeasure_restrict.mpr (PoincareForms.volume_cube_lt_top z hl).ne
  have hMem : MemLp (fun x => u.toFun x - integralAverage (cube z l) u.toFun) 2
      (volume.restrict (cube z l)) := u.memL2.sub (memLp_const _)
  have hG := u.gradMemL2.memLp_vecEuclideanNorm
  have hfin : ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * l)) *
      eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volume.restrict (cube z l)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top
  have h' := ENNReal.toReal_mono hfin h
  have hc : 0 ≤ (2 : ℝ) ^ d * (Real.sqrt d * l) := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h'
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg h' 2
  rw [mul_pow, toReal_eLpNorm_two_sq_eq_integral_sq hMem,
    toReal_eLpNorm_two_sq_eq_integral_sq hG] at hsq
  simpa only [vecEuclideanNorm_sq] using hsq

/-- Poincaré on each coordinate gives the squared gradient oscillation
bound on a retained cube. Apply it to the coordinate derivatives of the Poisson
solution in Section 15. -/
theorem setIntegral_vecNormSq_sub_mean_le (z : Vec d) {l : ℝ} (hl : 0 < l)
    (G : Fin d → H1Function (cube z l)) :
    let Q := cube z l
    let g : Vec d → Vec d := fun x i => (G i).toFun x
    (∫ x in Q, vecNormSq (g x - vectorIntegralAverage Q g)) ≤
      ((2 : ℝ) ^ d * (Real.sqrt d * l)) ^ 2 * (∑ i, ∫ x in Q, vecNormSq ((G i).grad x)) := by
  intro Q g
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr (PoincareForms.volume_cube_lt_top z hl).ne
  have he : (fun x => vecNormSq (g x - vectorIntegralAverage Q g)) =
      fun x => ∑ i, ((G i).toFun x - integralAverage Q (G i).toFun) ^ 2 := by
    funext x
    simp only [vecNormSq_eq_sum_sq, Pi.sub_apply, vectorIntegralAverage_apply, g]
  rw [he, integral_finsetSum _ (fun i _ => ?_), Finset.mul_sum]
  · exact Finset.sum_le_sum fun i _ => square_oscillation_one z hl (G i)
  · exact ((G i).memL2.sub (memLp_const (integralAverage Q (G i).toFun))).integrable_sq

end IsotropicDrift.Foundations.DirichletCore
