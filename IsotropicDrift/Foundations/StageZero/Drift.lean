/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DriftLimit.LDrift

/-! # The stage-zero drift bound -/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.StageZero

/-- The drift failure estimate in Section 10, using the first
estimate of Lemma l.drift (Section 6) and the amplitude bound
e.ded.eta0. The cubes on both sides use the volume-normalized norm. -/
theorem drift_failure (d : ℕ) (hd : 3 ≤ d) :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ α : ℝ, 1 < α → ∀ η : ℝ, 0 < η →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
        IsRandomEnvironment a bs → ScaleDecomposition P 1 η α a bs →
        ∀ (m₀ : ℕ) (z : Fin d → ℤ) (ε₀ L₀ : ℝ),
          η ≤ ((1 / 10 ^ 4) * ε₀ * L₀ ^ (-(5 / 4 : ℝ))) /
            (3 * Cb * (3 : ℝ) ^ m₀ * ((m₀ : ℝ) ^ 2 + 1)) →
          P {ω | ∃ x : PDE.Vec d,
            cube x ((3 : ℝ) ^ m₀) ⊆ cube (latticePoint z) (4 * (3 : ℝ) ^ m₀) ∧
            ENNReal.ofReal ((1 / 10 ^ 4) * ε₀ * L₀ ^ (-(5 / 4 : ℝ))) <
              ENNReal.ofReal ((3 : ℝ) ^ m₀) *
                avgLpNorm (2 * d : ℕ) (cube x ((3 : ℝ) ^ m₀))
                  (fun y => PDE.vecEuclideanNorm (bs m₀ ω y))} ≤
          ENNReal.ofReal ((1 / 2) * Real.exp (-(m₀ : ℝ) ^ 2)) := by
  obtain ⟨Cb, hCb, hdrift⟩ := DriftLimit.l_drift d hd
  refine ⟨Cb, hCb, ?_⟩
  intro α hα η hη Ω _ P _ a bs henv hscale m₀ z ε₀ L₀ hηmax
  let r : ℝ := 3 ^ m₀
  let t : ℝ := (m₀ : ℝ) ^ 2 + 1
  let T : ℝ := (1 / 10 ^ 4) * ε₀ * L₀ ^ (-(5 / 4 : ℝ))
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : 1 ≤ t := by dsimp [t]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hamp : r * (3 * (t * (Cb * (η * 1)))) ≤ T := by
    have h := (le_div_iff₀ (by positivity : 0 < 3 * Cb * r * t)).mp hηmax
    convert h using 1
    ring
  have hside : (3 : ℝ) ^ (m₀ + 2) = 9 * r := by rw [pow_add]; ring
  have htail := (hdrift α hα 1 η one_pos hη Ω P a bs henv hscale
    m₀ m₀ le_rfl z).1 t ht
  refine (measure_mono ?_).trans (htail.trans ?_)
  · intro ω hω
    obtain ⟨x, hx, hfail⟩ := hω
    by_contra hlarge
    have hlarge := le_of_not_gt (show ¬ ENNReal.ofReal (t * (Cb * (η * 1))) <
      avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ((3 : ℝ) ^ (m₀ + 2)))
        (fun y => PDE.vecEuclideanNorm (bs m₀ ω y)) from hlarge)
    have hsub := hx.trans (DriftLimit.cube_subset_cube (latticePoint z)
      (show 4 * r ≤ (3 : ℝ) ^ (m₀ + 2) by rw [hside]; linarith only [hr]))
    have hnorm := eLpNorm_mono_measure (p := (2 * d : ℕ))
      (fun y => PDE.vecEuclideanNorm (bs m₀ ω y)) (Measure.restrict_mono_set volume hsub)
    rw [DriftLimit.restrict_eLpNorm_cube_eq (by omega) x hr,
      DriftLimit.restrict_eLpNorm_cube_eq (by omega) (latticePoint z) (by positivity)] at hnorm
    have heq : ((3 : ℝ) ^ (m₀ + 2)) ^ (1 / 2 : ℝ) = r ^ (1 / 2 : ℝ) * 3 := by
      rw [hside, mul_comm (9 : ℝ), Real.mul_rpow hr.le (by norm_num)]
      rw [← Real.sqrt_eq_rpow (9 : ℝ)]
      rw [show Real.sqrt 9 = 3 by rw [← show (3 : ℝ) ^ 2 = 9 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [heq, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_assoc] at hnorm
    have hnorm := (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).ne' ENNReal.ofReal_ne_top).1 hnorm
    apply (not_lt_of_ge ?_) hfail
    change ENNReal.ofReal r * _ ≤ ENNReal.ofReal T
    calc
      _ ≤ ENNReal.ofReal r * (ENNReal.ofReal 3 *
          ENNReal.ofReal (t * (Cb * (η * 1)))) :=
        mul_le_mul' le_rfl (hnorm.trans (mul_le_mul' le_rfl hlarge))
      _ ≤ ENNReal.ofReal T := by
        rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)), ← ENNReal.ofReal_mul hr.le]
        exact ENNReal.ofReal_le_ofReal hamp
  · apply ENNReal.ofReal_le_ofReal
    have he : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num only [one_div, inv_inv, one_add_one_eq_two] at ⊢
      simpa only [one_add_one_eq_two] using (Real.add_one_le_exp (1 : ℝ))
    rw [show -t = -(m₀ : ℝ) ^ 2 + -1 by dsimp [t]; ring, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

end IsotropicDrift.StageZero
