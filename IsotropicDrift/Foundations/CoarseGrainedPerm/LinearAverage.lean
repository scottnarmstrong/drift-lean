/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.LinearVolume
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Averages under a linear change of variables

`⨍_{e '' U} F ∘ e⁻¹ = ⨍_U F` for an invertible continuous linear map `e` of `Vec d`.
-/

@[expose] public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory

variable {d : ℕ}

/-- The average of `F ∘ e⁻¹` over `e '' U` is the average of `F` over `U`. -/
theorem setAverage_comp_linearEquiv_symm (e : Vec d ≃L[ℝ] Vec d) (U : Set (Vec d))
    (F : Vec d → ℝ) :
    ⨍ y in e '' U, F (e.symm y) = ⨍ x in U, F x := by
  set k : ℝ := |(LinearMap.det e.toLinearMap)⁻¹| with hk
  have hdet : (LinearMap.det e.toLinearMap) ≠ 0 := isUnit_iff_ne_zero.mp e.toLinearEquiv.isUnit_det'
  have hk0 : k ≠ 0 := abs_ne_zero.2 (inv_ne_zero hdet)
  have hint : ∫ x in U, F x = k • ∫ y in e '' U, F (e.symm y) := by
    simpa [hk] using setIntegral_comp_linearEquiv e U (fun y => F (e.symm y))
  have hvol : (volume U).toReal = k * (volume (e '' U)).toReal := by
    have h := congrArg (fun m => m Set.univ) (map_linearEquiv_volumeOn e U)
    simp only [Measure.map_apply e.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul] at h
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  clear_value k
  rw [setAverage_eq, setAverage_eq, hint, Measure.real, Measure.real, hvol, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_inv]
  have := inv_mul_cancel₀ hk0
  linear_combination (-((volume (e '' U)).toReal⁻¹ * ∫ y in e '' U, F (e.symm y))) * this

end IsotropicDrift.Foundations
