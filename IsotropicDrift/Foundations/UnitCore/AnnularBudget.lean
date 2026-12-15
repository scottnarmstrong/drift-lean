/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import PDEFoundation.Measure.RestrictedVolume
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IsotropicDrift.Foundations.UnitCore.VolumePowers

/-!
# Drift budget on the annular comparison balls

The conversion in Section 13 is from the ordinary L²ᵈ norm of
(T2) to the volume-normalized L²ᵈ norm in t.harnack.
-/

public section

open PDE MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

/-- For a dimensional smallness threshold on the tolerance, (T2) gives
the normalized exterior Harnack budget in the paper. -/
theorem exists_annular_harnack_budget (d : ℕ) (hd : 3 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (x : Vec d) (s T ε L : ℝ), 0 < s → s ≤ T → 0 ≤ ε → ε ≤ δ → 1 ≤ L →
    ∀ f : Vec d → ℝ,
      T ^ (1 / 2 : ℝ) *
        (eLpNorm f (2 * d : ℕ) (volumeOn (euclideanBall x (2 * s)))).toReal ≤
          2 * ε * L ^ (-(5 / 4 : ℝ)) →
      s * (avgLpNorm (2 * d : ℕ) (euclideanBall x (2 * s)) f).toReal ≤ 1 := by
  let β := (volume (euclideanBall (0 : Vec d) 1)).toReal ^ (1 / (2 * (d : ℝ))) *
    (2 : ℝ) ^ (1 / 2 : ℝ)
  have hβ : 0 < β := mul_pos
    (Real.rpow_pos_of_pos (volume_euclideanBall_toReal_pos _ (by norm_num)) _)
    (Real.rpow_pos_of_pos two_pos _)
  refine ⟨β / 2, div_pos hβ two_pos, ?_⟩
  intro x s T ε L hs hsT hε hδ hL f hf
  let q := (avgLpNorm (2 * d : ℕ) (euclideanBall x (2 * s)) f).toReal
  let Q := (eLpNorm f (2 * d : ℕ) (volumeOn (euclideanBall x (2 * s)))).toReal
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have he : Q = β * s ^ (1 / 2 : ℝ) * q := by
    change (eLpNorm f (2 * d : ℕ) (volumeOn (euclideanBall x (2 * s)))).toReal = _
    rw [ordinary_norm_two_dim_eq_ball_factor (by omega) x (mul_pos two_pos hs) f,
      Real.mul_rpow zero_le_two hs.le]
    simp only [β, mul_assoc, q]
  have hsmall : s ^ (1 / 2 : ℝ) * Q ≤ 2 * ε :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.le hsT (by norm_num)) hQ).trans
      (hf.trans (mul_le_of_le_one_right (mul_nonneg zero_le_two hε)
        (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))))
  have hpow : s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) = s := by
    rw [← Real.rpow_add hs, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have heq : s ^ (1 / 2 : ℝ) * Q = β * (s * q) := by
    rw [he]
    calc _ = β * ((s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) * q) := by ring
      _ = _ := by rw [hpow]
  rw [heq] at hsmall
  apply le_of_mul_le_mul_left _ hβ
  simpa only [mul_one] using hsmall.trans (by linarith only [hδ] : 2 * ε ≤ β)

end IsotropicDrift.Foundations.UnitCore
