/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.LocalHolder
import PDEFoundation.Measure.LpPower
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The scalar energy estimate on a superlevel set

Cauchy–Schwarz and the localized Hölder estimate turn the weak testing
identity into the seminorm estimate used in both parts of Lemma l.truncation.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Truncation

/-- An energy identity supported on a level set gives a bound for the energy
seminorm with the power of that level set's measure from Hölder's inequality. -/
theorem energy_seminorm_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure ν] {d : ℕ} (hd : 3 ≤ d)
    {S : Set X} (hsub : ν.restrict S ≤ μ) {W F J : X → ℝ}
    (hW : MemLp W 2 μ) (hF : MemLp F (ENNReal.ofReal (2 * (d : ℝ))) ν)
    (hJ : Integrable J (ν.restrict S))
    (hWnon : ∀ᵐ x ∂μ, 0 ≤ W x) (hFnon : ∀ᵐ x ∂ν, 0 ≤ F x)
    (hdom : ∀ᵐ x ∂ν.restrict S, J x ≤ F x * W x)
    (he : (∫ x, W x ^ 2 ∂μ) = ∫ x in S, J x ∂ν) :
    (eLpNorm W 2 μ).toReal ≤ (eLpNorm F (ENNReal.ofReal (2 * (d : ℝ))) ν).toReal *
      (ν S).toReal ^ (((d : ℝ) - 1) / (2 * d)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (d : ℝ)) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hd'])
  let μS := ν.restrict S
  let : IsFiniteMeasure μS := inferInstanceAs (IsFiniteMeasure (ν.restrict S))
  have hFs : MemLp F 2 μS := (hF.restrict S).mono_exponent hp
  have hWs : MemLp W 2 μS := hW.mono_measure hsub
  have hFs' : MemLp F (ENNReal.ofReal 2) μS := by
    simpa only [ENNReal.ofReal_ofNat] using hFs
  have hWs' : MemLp W (ENNReal.ofReal 2) μS := by
    simpa only [ENNReal.ofReal_ofNat] using hWs
  have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_restrict_of_ae hFnon) (ae_mono hsub hWnon) hFs' hWs'
  have hrs (g : X → ℝ) (hg : MemLp g 2 μS) :
      (∫ x, g x ^ (2 : ℝ) ∂μS) ^ (1 / 2 : ℝ) = (eLpNorm g 2 μS).toReal := by
    simp only [Real.rpow_two, ← PDE.toReal_eLpNorm_two_sq_eq_integral_sq hg,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq ENNReal.toReal_nonneg]
  rw [hrs F hFs, hrs W hWs] at hmul
  have hle : (eLpNorm W 2 μ).toReal ^ 2 ≤
      (eLpNorm F 2 μS).toReal * (eLpNorm W 2 μ).toReal := by
    rw [PDE.toReal_eLpNorm_two_sq_eq_integral_sq hW, he]
    refine (integral_mono_ae hJ (hFs.integrable_mul hWs) hdom).trans (hmul.trans ?_)
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hW.eLpNorm_ne_top (eLpNorm_mono_measure W hsub))
      ENNReal.toReal_nonneg
  refine le_trans ?_ (toReal_eLpNorm_two_restrict_le hd hF S)
  by_cases hz : (eLpNorm W 2 μ).toReal = 0
  · rw [hz]
    exact ENNReal.toReal_nonneg
  · rw [pow_two] at hle
    exact le_of_mul_le_mul_right hle (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz))

end IsotropicDrift.Foundations.Truncation
