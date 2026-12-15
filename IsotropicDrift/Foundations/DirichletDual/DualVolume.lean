/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletCore.RetainedCover
public import PDEFoundation.Measure.BallVolume

/-!
# The `d`-th root of the exceptional volume

The paper, Section 15: `|E|^{1/d} ≤ C k^{1/d} ρ_*`,
with `k^{1/d} ≤ k^{1/2}` (`d ≥ 2`).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Foundations.DirichletDual

/-- `vol(⋃ B_{2ρ}(c))^{1/d} ≤ C(d) √k ρ`. -/
theorem exists_volume_root_enlarged_cover_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ (centers : Finset (Vec d)) {ρ : ℝ}, 0 < ρ →
      volume (⋃ c ∈ centers, eBall c (2 * ρ)) ≠ ⊤ ∧
      (volume (⋃ c ∈ centers, eBall c (2 * ρ))).toReal ^ (1 / (d : ℝ)) ≤
        Cv * Real.sqrt centers.card * ρ := by
  let ω : ℝ := (volume (euclideanBall (0 : Vec d) 1)).toReal
  have hω : 0 ≤ ω := ENNReal.toReal_nonneg
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨2 * ω ^ (1 / (d : ℝ)), by positivity, ?_⟩
  intro centers ρ hρ
  have hρ2 : 0 < 2 * ρ := by positivity
  have hfin : volume (euclideanBall (0 : Vec d) 1) ≠ ⊤ :=
    volume_euclideanBall_ne_top _ (by norm_num)
  have hball : eBall (0 : Vec d) (2 * ρ) = euclideanBall (0 : Vec d) (2 * ρ) := by
    ext x
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hρ2).symm
  have hv := volume_enlarged_cover_le centers hρ
  rw [hball, volume_euclideanBall_eq_unit_mul_of_pos _ hρ2] at hv
  have hfin' : (centers.card : ℝ≥0∞) * (ENNReal.ofReal ((2 * ρ) ^ d) *
      volume (euclideanBall (0 : Vec d) 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
  refine ⟨ne_top_of_le_ne_top hfin' hv, ?_⟩
  have ht := ENNReal.toReal_mono hfin' hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_natCast] at ht
  have hk : (0 : ℝ) ≤ centers.card := Nat.cast_nonneg _
  have h1 : (volume (⋃ c ∈ centers, eBall c (2 * ρ))).toReal ^ (1 / (d : ℝ)) ≤
      ((centers.card : ℝ) * ((2 * ρ) ^ d * ω)) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg ht (by positivity)
  refine h1.trans ?_
  have h2 : (((2 * ρ) ^ d : ℝ)) ^ (1 / (d : ℝ)) = 2 * ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ2.le, mul_one_div_cancel hd₀.ne', Real.rpow_one]
  have hkd : (centers.card : ℝ) ^ (1 / (d : ℝ)) ≤ Real.sqrt centers.card := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by positivity), Real.sqrt_zero]
    · have h1k : 1 ≤ (centers.card : ℝ) := by
        have : 0 < centers.card := by exact_mod_cast h
        exact_mod_cast this
      rw [Real.sqrt_eq_rpow]
      refine Real.rpow_le_rpow_of_exponent_le h1k ?_
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
  rw [Real.mul_rpow hk (by positivity), Real.mul_rpow (by positivity) hω, h2]
  calc (centers.card : ℝ) ^ (1 / (d : ℝ)) * (2 * ρ * ω ^ (1 / (d : ℝ)))
      ≤ Real.sqrt centers.card * (2 * ρ * ω ^ (1 / (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hkd (by positivity)
    _ = _ := by ring

end IsotropicDrift.Foundations.DirichletDual
