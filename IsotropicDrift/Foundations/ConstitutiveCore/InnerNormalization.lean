/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PoincareForms.Domains
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import IsotropicDrift.Foundations.ConstitutiveCore.L2Sizes
import Mathlib.MeasureTheory.Integral.Average

/-!
# Normalization on the inner cube

The side lengths have ratio `8/7`. Both value and flux estimates gain
exactly the square root of the volume ratio when expressed in underlined
norms (Section 11).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {S : Set (Vec d)}

/-- The conversion used for the volume-normalized value bound in Section 11. -/
theorem avgLpNorm_two_abs_eq_ofReal_sqrt_div {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict S)) (hS : 0 < volume S) (hSt : volume S ≠ ∞) :
    avgLpNorm 2 S (fun x => |f x|) =
      ENNReal.ofReal (Real.sqrt (∫ x in S, f x ^ 2) / Real.sqrt (volume.real S)) := by
  have hφ : MemLp (fun x => |f x|) 2 (volume.restrict S) := hf.norm
  have hvol : 0 < volume.real S := ENNReal.toReal_pos hS.ne' hSt
  have hft : eLpNorm (fun x => |f x|) 2 (volume.restrict S) ≠ ⊤ := hφ.eLpNorm_ne_top
  have ht : (volume S)⁻¹ ^ ((1 / (2 : ℝ≥0∞)).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr hS.ne')
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hSt,
    ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top ht hft), ENNReal.toReal_mul,
    toReal_eLpNorm_two_eq_sqrt_sq hφ, ← ENNReal.toReal_rpow,
    ENNReal.toReal_inv]
  simp only [sq_abs]
  have hhalf : ((1 / (2 : ℝ≥0∞)).toReal) = 1 / 2 := by
    rw [ENNReal.toReal_div]
    norm_num
  rw [hhalf, Real.inv_rpow ENNReal.toReal_nonneg, ← Real.sqrt_eq_rpow, div_eq_inv_mul, measureReal_def]

/-- The factor on the two normalized conclusions in Section 11. -/
theorem sqrt_volume_comparison_eq (c : Vec d) {H' : ℝ} (hH' : 0 < H') :
    Real.sqrt (volume.real (cube c (2 * H'))) =
      Real.sqrt ((8 / 7 : ℝ) ^ d) * Real.sqrt (volume.real (cube c (7 / 4 * H'))) := by
  have h₁ : 0 < 2 * H' := by positivity
  have h₂ : 0 < 7 / 4 * H' := by positivity
  rw [measureReal_def, measureReal_def, PoincareForms.volume_cube c h₁, PoincareForms.volume_cube c h₂,
    ENNReal.toReal_ofReal (pow_nonneg h₁.le _), ENNReal.toReal_ofReal (pow_nonneg h₂.le _),
    ← Real.sqrt_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 7) _), ← mul_pow]
  congr 2
  ring

/-- The average gradient energy in the flux conclusion of Section 11 is
the sum of the unnormalized coordinate energies divided by volume. -/
theorem sqrt_setAverage_test_energy_eq (hS : 0 < volume.real S) (t : Fin d → H10Function S) :
    Real.sqrt (⨍ x in S, ∑ i, vecNormSq ((t i).grad x)) =
      Real.sqrt (∑ i, ∫ x in S, vecNormSq ((t i).grad x)) / Real.sqrt (volume.real S) := by
  rw [setAverage_eq, smul_eq_mul, integral_finsetSum _ (fun i _ =>
    integrableOn_vecNormSq_of_memVectorL2On (t i).gradMemL2),
    Real.sqrt_mul (inv_nonneg.mpr hS.le), Real.sqrt_inv, div_eq_inv_mul]

end IsotropicDrift.Foundations.ConstitutiveCore
