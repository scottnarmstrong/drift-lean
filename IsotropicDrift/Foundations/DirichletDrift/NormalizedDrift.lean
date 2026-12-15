/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Foundations.RoughDrift.Exponents
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The normalized drift norm on a cube

The paper, Section 15. On a cube of side `R` in
dimension `d`, `R · ‖v‖_{L̲^{2d}} = R^{1/2} ‖v‖_{L^{2d}}` (`ϑ = R^{1/2} T`).
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.Foundations.DirichletDrift

/-- `R · ‖v‖_{L̲^{2d}(U)} = R^{1/2} ‖v‖_{L^{2d}(U)}` on the cube `U` of side `R`. -/
theorem mul_avgLpNorm_drift_eq {d : ℕ} (hd : 1 ≤ d) (xU : Vec d) {R : ℝ} (hR : 0 < R)
    (v : Vec d → ℝ) :
    R * (avgLpNorm (driftExponent d) (cube xU R) v).toReal =
      Real.sqrt R * (eLpNorm v (driftExponent d) (volume.restrict (cube xU R))).toReal := by
  have hvol := PoincareForms.volume_cube xU hR
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ (by rw [hvol]; exact ENNReal.ofReal_ne_top), ENNReal.toReal_mul, hvol]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have he : (1 / driftExponent d).toReal = (2 * (d : ℝ))⁻¹ := by
    rw [driftExponent, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
  have hpow : ((ENNReal.ofReal (R ^ d))⁻¹ ^ (1 / driftExponent d).toReal).toReal =
      (Real.sqrt R)⁻¹ := by
    rw [he, ← ENNReal.toReal_rpow, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hR.le,
      Real.sqrt_eq_rpow]
    congr 2
    field_simp
  rw [hpow]
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR.le
  have h2 : R * (Real.sqrt R)⁻¹ = Real.sqrt R := by
    rw [mul_inv_eq_iff_eq_mul₀ hs.ne', hsq]
  rw [← mul_assoc, h2]

end IsotropicDrift.Foundations.DirichletDrift
