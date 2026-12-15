/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Division of the weak equations by the ellipticity scale (Section 5).
The scalar factors in the norms are those of Section 1. -/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.MainDeduction

open PDE

variable {d : ℕ}

private theorem dot_smul_left (k : ℝ) (v z : Vec d) :
    vecDot (k • v) z = k * vecDot v z := by
  simp only [vecDot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Scaling all coefficients and the source by a nonzero scalar preserves the weak
equation for the same Sobolev function (Section 5). -/
theorem weakSolution_smul_iff {U : Set (Vec d)} {a : Vec d → Mat d} {b : Vec d → Vec d}
    {f : Vec d → ℝ} {u : H1Function U} {k : ℝ} (hk : k ≠ 0) :
    IsWeakSolution U (fun x => k • a x) (fun x => k • b x) (fun x => k * f x) u ↔
      IsWeakSolution U a b f u := by
  unfold IsWeakSolution
  apply forall_congr'
  intro φ
  have hA (x : Vec d) : vecDot (matVecMul (k • a x) (u.grad x)) (φ.grad x) =
      k * vecDot (matVecMul (a x) (u.grad x)) (φ.grad x) := by
    change vecDot ((k • a x).mulVec (u.grad x)) (φ.grad x) = _
    rw [Matrix.smul_mulVec, dot_smul_left]
    rfl
  have hB (x : Vec d) : vecDot (k • b x) (u.grad x) * φ.toFun x =
      k * (vecDot (b x) (u.grad x) * φ.toFun x) := by
    rw [dot_smul_left, mul_assoc]
  simp only [hA, hB, mul_assoc, integral_const_mul, ← mul_add, mul_right_inj' hk]
  simp only [IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hk)]

/-- The scale factor passes through the volume-normalized norm
(Section 1 and Section 5). -/
theorem avgLpNorm_const_mul (U : Set (Vec d)) (p : ℝ≥0∞) (f : Vec d → ℝ) (k : ℝ) :
    avgLpNorm p U (fun x => k * f x) = ENNReal.ofReal |k| * avgLpNorm p U f := by
  change eLpNorm (k • f) p _ = ENNReal.ofReal |k| * eLpNorm f p _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]

/-- The scale factor passes through the Hölder seminorm
(Section 1 and Section 5). -/
theorem holderSeminorm_const_mul (U : Set (Vec d)) (s : ℝ) (f : Vec d → ℝ) (k : ℝ) :
    holderSeminorm U s (fun x => k * f x) =
      ENNReal.ofReal |k| * holderSeminorm U s f := by
  unfold holderSeminorm
  simp only [ENNReal.mul_iSup, ← mul_sub, abs_mul, mul_div_assoc,
    ENNReal.ofReal_mul (abs_nonneg k)]

end IsotropicDrift.MainDeduction

end
