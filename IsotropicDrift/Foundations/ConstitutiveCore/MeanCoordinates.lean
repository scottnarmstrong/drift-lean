/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Pairing
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PDEFoundation.Ambient.Basis

/-!
# Coordinates of the volume-weighted signed mean

The square root of the cube volume converts each coordinate average
to the corresponding integral divided by the square root of that
volume (Section 11).
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {Q : Set (Vec d)}

/-- Coordinate normalization for the grid sum in Section 11. -/
theorem abs_sqrt_volume_setAverage_coordinate {J : Vec d → Vec d}
    (hJ : MemVectorL2On Q J) (hvol : 0 < volume.real Q) (hQ : Bornology.IsBounded Q)
    (i : Fin d) :
    |Real.sqrt (volume.real Q) * (⨍ x in Q, J x) i| =
      |∫ x in Q, vecDot (basisVec i) (J x)| / Real.sqrt (volume.real Q) := by
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  have intJ : IntegrableOn J Q := (memLp_pi_iff.mpr hJ).integrable (by norm_num)
  have he := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integral_comp_comm intJ
  change (∫ x in Q, J x i) = (∫ x in Q, J x) i at he
  rw [setAverage_eq, Pi.smul_apply, smul_eq_mul, ← he]
  simp only [vecDot_comm (basisVec i), vecDot_basisVec_right]
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (inv_nonneg.mpr hvol.le)]
  have hs : 0 < Real.sqrt (volume.real Q) := Real.sqrt_pos.mpr hvol
  rw [← Real.sq_sqrt hvol.le]
  rw [Real.sqrt_sq hs.le]
  field_simp

/-- The sum of squared volume-weighted coordinates is exactly the
volume-weighted squared Euclidean norm (Section 11). -/
theorem sum_sqrt_mul_coordinate_sq (a : Vec d) {v : ℝ} (hv : 0 ≤ v) :
    ∑ i, (Real.sqrt v * a i) ^ 2 = v * vecNormSq a := by
  simp only [mul_pow, Real.sq_sqrt hv, vecNormSq_eq_sum_sq, Finset.mul_sum]

end IsotropicDrift.Foundations.ConstitutiveCore
