/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Measure.NormalizedLp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Conversion of the residual estimates on cubes (Section 12) -/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem cube_rpow_volume_dim (hd : 0 < d) {x : Vec d} {R : ℝ} :
    volume (cube x R) ^ (((d : ℕ) : ℝ≥0∞).toReal)⁻¹ = ENNReal.ofReal R := by
  rw [DriftLimit.volume_cube, ENNReal.toReal_natCast, ← ENNReal.rpow_natCast_mul]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mul_inv_cancel₀ hd', ENNReal.rpow_one]

private theorem eLpNorm_dim_eq_cube_side_mul (hd : 0 < d) {x : Vec d} {R : ℝ} (hR : 0 < R)
    (f : Vec d → ℝ) :
    eLpNorm f (d : ℕ) (volume.restrict (cube x R)) =
      ENNReal.ofReal R * avgLpNorm (d : ℕ) (cube x R) f := by
  have hpos : 0 < volume (cube x R) := by
    rw [DriftLimit.volume_cube]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hR) _
  have htop : volume (cube x R) < ∞ := by
    rw [DriftLimit.volume_cube]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have h := eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hpos htop (d : ℕ) f
  change _ = volume (cube x R) ^ (1 / ((d : ℕ) : ℝ≥0∞)).toReal * _ at h
  rwa [one_div, ENNReal.toReal_inv, cube_rpow_volume_dim hd] at h

/-- The factor on the residual in Section 12 is the side of the containing cube.
The input norm is volume-normalized with exponent `2d`. The output is the ordinary
restricted norm with exponent `d`, on a subset of the cube outside the pending material. -/
theorem residual_eLpNorm_le_of_avgLpNorm (hd : 0 < d) {x : Vec d} {R : ℝ} (hR : 0 < R)
    {D Pm : Set (Vec d)} (hPm : MeasurableSet Pm) (hD : D ⊆ cube x R \ Pm)
    (e : Vec d → Vec d) :
    eLpNorm (fun y => vecEuclideanNorm (e y)) (d : ℕ) (volume.restrict D) ≤
      ENNReal.ofReal R * avgLpNorm (2 * d : ℕ) (cube x R)
        (Pmᶜ.indicator fun y => vecEuclideanNorm (e y)) := by
  let f : Vec d → ℝ := fun y => vecEuclideanNorm (e y)
  have he : eLpNorm (Pmᶜ.indicator f) (d : ℕ) (volume.restrict (cube x R)) =
      eLpNorm f (d : ℕ) (volume.restrict (cube x R \ Pm)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hPm.compl, Measure.restrict_restrict hPm.compl,
      inter_comm]
    rfl
  have hpos : 0 < volume (cube x R) := by
    rw [DriftLimit.volume_cube]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hR) _
  have htop : volume (cube x R) < ∞ := by
    rw [DriftLimit.volume_cube]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hExp : ((d : ℕ) : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show d ≤ 2 * d by omega)
  calc
    _ ≤ eLpNorm f (d : ℕ) (volume.restrict (cube x R \ Pm)) :=
      eLpNorm_mono_measure f (Measure.restrict_mono_set volume hD)
    _ = _ := he.symm
    _ ≤ _ := by
      rw [eLpNorm_dim_eq_cube_side_mul hd hR]
      exact mul_le_mul_right (Foundations.PoincareForms.avgLpNorm_mono_exponent hExp hpos htop _) _

end IsotropicDrift.Construction

end
