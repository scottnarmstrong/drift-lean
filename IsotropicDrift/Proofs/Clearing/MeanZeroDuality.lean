/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.LpConjugateBoundFromTests
public import PDEFoundation.Sobolev.Inequalities.ConvexSobolevPoincareNormalizedMean
public import PDEFoundation.Sobolev.W1p.Mean

/-!
# Mean-zero duality for the exterior Poincaré argument

For the passage from mean-zero tests to the oscillation bound at Section 8 of an earlier version.
Centering a bounded test preserves its pairing with the centered
value. The resulting (L^s) estimate has a factor at most two.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Removing the average increases a restricted (L^h) norm by at
most two. -/
private theorem eLpNorm_sub_average_le_two {U : Set (Vec d)} (h₀ : 0 < volume U)
    (hfin : volume U < ∞) {h : ℝ≥0∞} (hh : 1 ≤ h) {g : Vec d → ℝ}
    (hg : MemLpOn U h g) :
    eLpNormOn U h (fun x => g x - integralAverage U g) ≤ 2 * eLpNormOn U h g := by
  let μ := normalizedVolumeOn U
  let : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top h₀ hfin
  have hμ := memLp_normalizedVolumeOn_of_memLpOn hg h₀
  have H := eLpNorm_sub_integral_le μ hh hμ 0
  simp only [sub_zero, integral_normalizedVolumeOn_eq_integralAverage, μ] at H
  rw [eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn h₀ hfin h,
    eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn h₀ hfin h, mul_left_comm 2]
  exact mul_le_mul_right H _

/-- The duality step for the exterior Poincaré inequality. A bound against bounded measurable
mean-zero data gives the Poincaré oscillation bound, represented by
the actual scalar average. The test exponent is exactly (s'). -/
theorem eLpNorm_sub_average_le_of_meanZero_tests {U : Set (Vec d)}
    (h₀ : 0 < volume U) (hfin : volume U < ∞) {s A : ℝ} (hs : 1 < s) (hA : 0 ≤ A)
    {u : Vec d → ℝ} (hum : Measurable u) (hu : IntegrableOn u U)
    (hPair : ∀ g : Vec d → ℝ, Measurable g →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C) → MeanZeroOn U g →
      |∫ x in U, g x * u x| ≤ A * (eLpNormOn U (ENNReal.ofReal (s / (s - 1))) g).toReal) :
    eLpNormOn U (ENNReal.ofReal s) (fun x => u x - integralAverage U u) ≤ ENNReal.ofReal (2 * A) := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin.ne
  let h := ENNReal.ofReal (s / (s - 1))
  have hh : 1 ≤ h := ENNReal.one_le_ofReal.mpr (Real.HolderConjugate.conjExponent hs).symm.lt.le
  let m := integralAverage U u
  let f := fun x => u x - m
  have hf : Integrable f (volumeOn U) := hu.sub (integrable_const _)
  have hfm : Measurable f := hum.sub measurable_const
  have htest (φ : Vec d → ℝ) (hφ : Measurable φ) (hφB : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |φ x| ≤ C) :
      |∫ x in U, φ x * f x| ≤ (2 * A) * (eLpNormOn U h φ).toReal := by
    obtain ⟨C, hC, hφC⟩ := hφB
    let mφ := integralAverage U φ
    let φ₀ := fun x => φ x - mφ
    have hmφ : Measurable φ₀ := hφ.sub measurable_const
    have hφLp : MemLpOn U h φ := memLp_of_bounded
      (ae_of_all _ fun x => abs_le.mp (hφC x)) hφ.aestronglyMeasurable h
    have hφi : IntegrableOn φ U := hφLp.integrable hh
    have hφz : MeanZeroOn U φ₀ := meanZeroOn_sub_integralAverage hφi h₀ hfin
    have hφF : ∀ x, |φ₀ x| ≤ C + |mφ| := fun x => (abs_sub _ _).trans (add_le_add (hφC x) le_rfl)
    have huφ : Integrable (fun x => φ x * u x) (volumeOn U) :=
      hu.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hφC x))
    have hmU : mφ * (∫ y in U, u y) = m * (∫ y in U, φ y) := by
      unfold mφ m integralAverage
      ring
    have he : (∫ x in U, φ x * f x) = ∫ x in U, φ₀ x * u x := by
      simp only [f, φ₀, mul_sub, sub_mul]
      rw [integral_sub huφ (hφi.mul_const _), integral_sub huφ (hu.const_mul _),
        integral_mul_const, integral_const_mul, hmU, mul_comm _ m]
    have hn := eLpNorm_sub_average_le_two h₀ hfin hh hφLp
    have hLt : eLpNormOn U h φ₀ ≠ ∞ := (hφLp.sub (memLp_const mφ)).eLpNorm_ne_top
    have hfin₂ : (2 : ℝ≥0∞) * eLpNormOn U h φ ≠ ∞ := ENNReal.mul_ne_top (by finiteness) hφLp.eLpNorm_ne_top
    have hN := (ENNReal.toReal_le_toReal hLt hfin₂).mpr hn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hN
    rw [he]
    exact (hPair φ₀ hmφ ⟨_, add_nonneg hC (abs_nonneg _), hφF⟩ hφz).trans
      ((mul_le_mul_of_nonneg_left hN hA).trans_eq (by ring))

  obtain ⟨hLp, hbound⟩ := memLp_and_eLpNorm_le_of_bounded_conjugate_tests (M := 2 * A) hs
    (mul_nonneg (by norm_num) hA) hfm hf htest
  change eLpNorm f (ENNReal.ofReal s) (volumeOn U) ≤ _
  rw [← ENNReal.ofReal_toReal hLp.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hbound

end IsotropicDrift.Construction
