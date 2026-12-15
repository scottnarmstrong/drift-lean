/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import IsotropicDrift.Foundations.HarnackTools.Absorption
import Mathlib.MeasureTheory.Integral.MeanInequalities
import PDEFoundation.Measure.LpPower

/-!
# Absorption of the three lower-order terms

The integrated Cauchy–Schwarz estimates of Section 9.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

private theorem integral_abs_le_mul_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {W P J : X → ℝ} (hW : AEStronglyMeasurable W μ)
    (hP : MemLp P 2 μ) (hJ : MemLp J 2 μ)
    {C : ℝ} (hC : 0 ≤ C) (hP₀ : ∀ᵐ x ∂μ, 0 ≤ P x) (hJ₀ : ∀ᵐ x ∂μ, 0 ≤ J x)
    (habs : ∀ᵐ x ∂μ, |W x| ≤ C * (P x * J x)) :
    Integrable W μ ∧ |∫ x, W x ∂μ| ≤ C * (eLpNorm P 2 μ).toReal * (eLpNorm J 2 μ).toReal := by
  have hPJ := hP.integrable_mul hJ
  have hCpj := hPJ.const_mul C
  have hWint : Integrable W μ := hCpj.mono' hW
    (habs.mono fun x hx => by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hx)
  refine ⟨hWint, ?_⟩
  have hnorm (f : X → ℝ) (hf : MemLp f 2 μ) :
      (∫ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = (eLpNorm f 2 μ).toReal := by
    simp only [Real.rpow_two, ← PDE.toReal_eLpNorm_two_sq_eq_integral_sq hf,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hP₀ hJ₀
    (by simpa only [ENNReal.ofReal_ofNat] using hP) (by simpa only [ENNReal.ofReal_ofNat] using hJ)
  rw [hnorm P hP, hnorm J hJ] at hmul
  calc
    |∫ x, W x ∂μ| ≤ ∫ x, |W x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, C * (P x * J x) ∂μ := integral_mono_ae hWint.abs hCpj habs
    _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hmul hC

/-- The common scalar estimate in Section 9. The
three terms are dominated by the respective products of two square-integrable factors. -/
theorem tested_energy_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {I P J A B D E : X → ℝ} (hI : MemLp I 2 μ) (hP : MemLp P 2 μ) (hJ : MemLp J 2 μ)
    (hI₀ : ∀ᵐ x ∂μ, 0 ≤ I x) (hP₀ : ∀ᵐ x ∂μ, 0 ≤ P x) (hJ₀ : ∀ᵐ x ∂μ, 0 ≤ J x)
    (hA : Integrable A μ) (hB : AEStronglyMeasurable B μ)
    (hD : AEStronglyMeasurable D μ) (hE : AEStronglyMeasurable E μ)
    {c C m : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hm : 0 ≤ m)
    (hmain : c * (eLpNorm I 2 μ).toReal ^ 2 ≤ |∫ x, A x ∂μ|)
    (hb : ∀ᵐ x ∂μ, |B x| ≤ (C * m) * (P x * I x))
    (hd : ∀ᵐ x ∂μ, |D x| ≤ (C * m) * (J x * I x))
    (he : ∀ᵐ x ∂μ, |E x| ≤ C * (P x * J x))
    (hzero : ∫ x, A x + B x + D x + E x ∂μ = 0) :
    (eLpNorm I 2 μ).toReal ^ 2 ≤
      2 * C ^ 2 * (m ^ 2 / c ^ 2 + 1 / c) *
        ((eLpNorm P 2 μ).toReal ^ 2 + (eLpNorm J 2 μ).toReal ^ 2) := by
  have hC₀ := zero_le_one.trans hC
  obtain ⟨hBi, hBb⟩ := integral_abs_le_mul_L2 hB hP hI (mul_nonneg hC₀ hm) hP₀ hI₀ hb
  obtain ⟨hDi, hDb⟩ := integral_abs_le_mul_L2 hD hJ hI (mul_nonneg hC₀ hm) hJ₀ hI₀ hd
  obtain ⟨hEi, hEb⟩ := integral_abs_le_mul_L2 hE hP hJ hC₀ hP₀ hJ₀ he
  have h₁ := integral_add ((hA.add hBi).add hDi) hEi
  have h₂ := integral_add (hA.add hBi) hDi
  have h₃ := integral_add hA hBi
  simp only [Pi.add_apply] at h₁ h₂
  rw [h₁, h₂, h₃] at hzero
  have hsum : |∫ x, A x ∂μ| ≤
      |∫ x, B x ∂μ| + |∫ x, D x ∂μ| + |∫ x, E x ∂μ| := by
    rw [show (∫ x, A x ∂μ) = -((∫ x, B x ∂μ) + (∫ x, D x ∂μ) + (∫ x, E x ∂μ)) by
      linarith only [hzero], abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  apply energy_le_of_quadratic hc hC hm ENNReal.toReal_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [Real.sqrt_sq ENNReal.toReal_nonneg]
  refine (hmain.trans (hsum.trans (add_le_add (add_le_add hBb hDb) hEb))).trans_eq ?_
  ring

end IsotropicDrift.Foundations.HarnackCore

end
