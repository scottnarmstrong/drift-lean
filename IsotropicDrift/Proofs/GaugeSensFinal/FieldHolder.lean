/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Foundations.GaugeSens.Holder
import IsotropicDrift.Proofs.GaugeSens.MatrixMagnitude
import PDEFoundation.Measure.VectorForcingZeroExtension

/-!
# Normalized Hölder estimates for field pairings

The paper, Section 12: the normalized Hölder inequality with exponents
`(4d, 4d, 2d/(2d-1))` for a pairing `A · B C` of two fields through a coefficient field, in the
form used for the fill terms. The fields are plain vector fields; `H¹` functions are not needed.
-/

public section

open MeasureTheory Set Filter PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A field in `L^t(Q)` has `L^t` norm of its localized magnitude for the normalized measure. -/
theorem memLp_avg_norm_indicator {Q : Set (Vec d)} (hQ0 : volume Q ≠ 0) {t : ℝ≥0∞}
    {A : Vec d → Vec d} (hA : VecMemLp t Q A) {E : Set (Vec d)} (hE : MeasurableSet E) :
    MemLp (E.indicator fun x => vecEuclideanNorm (A x)) t
      ((volume Q)⁻¹ • volume.restrict Q) := by
  have h := (GradMemLpOn.memLp_vecEuclideanNorm (show GradMemLpOn Q t A from hA)).indicator hE
  exact h.smul_measure (ENNReal.inv_ne_top.mpr hQ0)

/-- Normalized Hölder with exponents `(4d, 4d, 2d/(2d-1))` for `∫_E A · (B C)`. -/
theorem avg_field_integral_le (hd : 3 ≤ d) {Q E : Set (Vec d)} (hE : MeasurableSet E)
    (hEQ : E ⊆ Q) (hQ0 : volume Q ≠ 0) {A C : Vec d → Vec d} {B : Vec d → Mat d}
    (hA : VecMemLp ((4 * d : ℕ) : ℝ≥0∞) Q A) (hC : VecMemLp ((4 * d : ℕ) : ℝ≥0∞) Q C)
    (hB : MemLp (E.indicator fun x => matOpNorm (B x))
      (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) ((volume Q)⁻¹ • volume.restrict Q)) :
    ENNReal.ofReal |(∫ x in E, vecDot (A x) (matVecMul (B x) (C x))) / volume.real Q| ≤
      avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q (E.indicator fun x => vecEuclideanNorm (A x)) *
        avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q (E.indicator fun x => vecEuclideanNorm (C x)) *
        avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) Q
          (E.indicator fun x => matOpNorm (B x)) := by
  let a := fun x => vecDot (A x) (matVecMul (B x) (C x))
  have ha := Foundations.GaugeSens.avg_abs_integral_le_mul_avgLpNorm d hd
    (memLp_avg_norm_indicator hQ0 hA hE) (memLp_avg_norm_indicator hQ0 hC hE) hB
    (a := E.indicator a) <| Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ E
      · simp only [indicator_of_mem hx, a]
        exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
          ((mul_le_mul_of_nonneg_left (vecEuclideanNorm_matVecMul_le (B x) (C x))
            (vecEuclideanNorm_nonneg _)).trans_eq (by ring))
      · simp [indicator_of_notMem hx]
  rw [setAverage_eq, smul_eq_mul, integral_indicator hE, Measure.restrict_restrict_of_subset hEQ,
    ← div_eq_inv_mul] at ha
  exact ha

end IsotropicDrift.Construction

end
