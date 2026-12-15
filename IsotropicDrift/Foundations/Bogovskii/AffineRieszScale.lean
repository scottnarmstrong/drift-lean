/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RieszAverageBound
public import PDEFoundation.PDE.DGNM.ScalingMeasure

/-!
# Affine scaling of the order-one Riesz majorant

The volume contributes the power (d), and the radial
kernel contributes the power (1-d).
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The order-one Riesz potential scales as length when the input
amplitude is held fixed. -/
theorem ofReal_mul_lintegralRieszOn_affine {d : ℕ} (c : Vec d) {R : ℝ} (hR : 0 < R)
    (U : Set (Vec d)) {g : Vec d → ℝ≥0∞}
    (hg : AEMeasurable g (volumeOn (translateSet c (R • U)))) (y : Vec d) :
    ENNReal.ofReal R * lintegralRieszOn U (fun z => g (R • z + c)) y =
      lintegralRieszOn (translateSet c (R • U)) g (R • y + c) := by
  let k : ℝ := (1 : ℝ) - d
  let a := ENNReal.ofReal (R ^ k)
  let b := ENNReal.ofReal ((R ^ d)⁻¹)
  let S := translateSet c (R • U)
  have hdif (z : Vec d) : (R • y + c) - (R • z + c) = R • (y - z) := by
    rw [add_sub_add_right_eq_sub, smul_sub]
  have he (z : Vec d) :
      ENNReal.ofReal (vecEuclideanNorm ((R • y + c) - (R • z + c)) ^ k) * g (R • z + c) =
        a * (ENNReal.ofReal (vecEuclideanNorm (y - z) ^ k) * g (R • z + c)) := by
    rw [hdif, vecEuclideanNorm_smul, abs_of_pos hR, Real.mul_rpow hR.le (vecEuclideanNorm_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), mul_assoc]
  have h := DGNM.setLIntegral_comp_affineScale c hR U
    (fun x => ENNReal.ofReal (vecEuclideanNorm ((R • y + c) - x) ^ k) * g x)
  simp_rw [he] at h
  have hmap : AEMeasurable g (Measure.map (fun z : Vec d => R • z + c) (volumeOn U)) := by
    rw [DGNM.map_affineScale_volumeOn c hR U]
    exact hg.smul_measure _
  have hmeas : AEMeasurable
      (fun z => ENNReal.ofReal (vecEuclideanNorm (y - z) ^ k) * g (R • z + c)) (volumeOn U) :=
    (ENNReal.measurable_ofReal.comp
      ((continuous_vecEuclideanNorm.comp (continuous_const.sub continuous_id)).measurable.pow_const k)).aemeasurable.mul
      (hmap.comp_measurable (DGNM.affineScale c hR.ne').measurable)
  rw [lintegral_const_mul'' a hmeas] at h
  change a * lintegralRieszOn U (fun z => g (R • z + c)) y =
    b * lintegralRieszOn S g (R • y + c) at h
  have hbt : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb₀ : b ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR d))).ne'
  have hba : b⁻¹ * a = ENNReal.ofReal R := by
    dsimp only [b, a, k]
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hR d), inv_inv,
      ← ENNReal.ofReal_mul (pow_nonneg hR.le d), Real.rpow_sub hR,
      Real.rpow_one, Real.rpow_natCast]
    congr 1
    field_simp
  have H := congrArg (fun x => b⁻¹ * x) h
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hb₀ hbt, one_mul, hba] using H

end IsotropicDrift.Foundations.Bogovskii
