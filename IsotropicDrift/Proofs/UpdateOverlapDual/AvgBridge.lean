/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapDual.Duality
public import PDEFoundation.Measure.NormalizedLp
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PDEFoundation.Measure.BallVolume

/-!
# The normalized measure on `V₂` and the averages of the duality

The normalized volume `normalizedVolumeOn V = |V|^{-1} 1_V dx` is a probability measure for a set of
positive finite volume; `avgLpNorm p V = ‖·‖_{L^p(normalizedVolumeOn V)}`. Here: the average of
`|φ|` is at most the `L̲^{2d}` norm (`avg_abs_le_one`), and the duality
`avgLpNorm_le_of_pairing` in terms of the averages `|V|^{-1} ∫_V φ g`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift PDE

variable {d : ℕ}

theorem avgLpNorm_eq_eLpNorm_normalized (p : ℝ≥0∞) (V : Set (Vec d)) (v : Vec d → ℝ) :
    avgLpNorm p V v = eLpNorm v p (normalizedVolumeOn V) := rfl

/-- The integral against the normalized volume is the average. -/
theorem integral_normalizedVolumeOn (V : Set (Vec d)) (f : Vec d → ℝ) :
    ∫ x, f x ∂(normalizedVolumeOn V) = (volume V).toReal⁻¹ * ∫ x in V, f x := by
  rw [normalizedVolumeOn, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

/-- **The average of `|φ|` is at most the `L̲^{2d}` norm.** -/
theorem avg_abs_le_one {V : Set (Vec d)} (hV0 : 0 < volume V) (hVt : volume V < ⊤) (hd : 1 ≤ d)
    {φ : Vec d → ℝ} (hφ : MemLp φ (ENNReal.ofReal (2 * (d : ℝ))) (volumeOn V))
    (hn : eLpMeanNormOn V (ENNReal.ofReal (2 * (d : ℝ))) φ ≤ 1) :
    IntegrableOn φ V ∧ (volume V).toReal⁻¹ * ∫ x in V, |φ x| ≤ 1 := by
  have := isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hV0 hVt
  have hφm : AEStronglyMeasurable φ (normalizedVolumeOn V) :=
    by unfold normalizedVolumeOn; exact hφ.aestronglyMeasurable.smul_measure _
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (d : ℝ)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)
  have h1 : eLpNorm φ 1 (normalizedVolumeOn V) ≤ 1 :=
    (eLpNorm_le_eLpNorm_of_exponent_le hle).trans hn
  rw [eLpNorm_one_eq_lintegral_enorm hφm] at h1
  have hint : Integrable φ (normalizedVolumeOn V) :=
    And.intro hφm (lt_of_le_of_lt h1 ENNReal.one_lt_top)
  refine ⟨(integrable_normalizedVolumeOn_iff hV0 hVt).mp hint, ?_⟩
  rw [← integral_normalizedVolumeOn]
  have : ∫ x, |φ x| ∂(normalizedVolumeOn V) = (∫⁻ x, ‖φ x‖ₑ ∂(normalizedVolumeOn V)).toReal := by
    rw [← integral_norm_eq_lintegral_enorm hφm]
    simp only [Real.norm_eq_abs]
  rw [this]
  have h2 : (∫⁻ x, ‖φ x‖ₑ ∂(normalizedVolumeOn V)).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h1
    simpa using this
  exact h2

/-- **Duality in terms of the averages** (Section 11): `X = ‖g‖_{L̲^q(V)}` with `q = (2d)'` is at
most `B` as soon as `|V|^{-1}∫_V φ g ≤ B` for every `φ` with `‖φ‖_{L̲^{2d}(V)} ≤ 1` vanishing where
`g` does. -/
theorem avgLpNorm_le_of_pairing (hd : 1 ≤ d) {V : Set (Vec d)} (hV0 : 0 < volume V)
    (hVt : volume V < ⊤) {g : Vec d → ℝ}
    (hg : MemLp g (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))) (volumeOn V)) {B : ℝ}
    (h : ∀ φ : Vec d → ℝ, MemLp φ (ENNReal.ofReal (2 * (d : ℝ))) (volumeOn V) →
      eLpMeanNormOn V (ENNReal.ofReal (2 * (d : ℝ))) φ ≤ 1 → (∀ x, g x = 0 → φ x = 0) →
      (volume V).toReal⁻¹ * ∫ x in V, φ x * g x ≤ B) :
    avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))) V g ≤ ENNReal.ofReal B := by
  have := isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hV0 hVt
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 1 < 2 * (d : ℝ) / (2 * d - 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hne : (2 * (d : ℝ) - 1) ≠ 0 := by linarith
  have hqq : (2 * (d : ℝ) / (2 * d - 1) - 1) * (2 * d) = 2 * d / (2 * d - 1) := by
    field_simp
    ring
  have hvt : volume V ≠ ⊤ := hVt.ne
  rw [avgLpNorm_eq_eLpNorm_normalized]
  refine eLpNorm_le_of_dual hq (by linarith) hqq (by
    unfold normalizedVolumeOn; exact hg.smul_measure (ENNReal.inv_ne_top.mpr hV0.ne')) ?_
  intro φ hφ hφ1 hvan
  have hφ' : MemLp φ (ENNReal.ofReal (2 * (d : ℝ))) (volumeOn V) := by
    rw [← volume_smul_normalizedVolumeOn_eq_volumeOn hV0 hVt]
    exact hφ.smul_measure hvt
  rw [integral_normalizedVolumeOn]
  exact h φ hφ' hφ1 hvan

end IsotropicDrift.UpdateOverlapDual

end
