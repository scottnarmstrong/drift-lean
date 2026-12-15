/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.PairingBounds
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import IsotropicDrift.Foundations.HarnackCore.TestAbsorption
import PDEFoundation.Measure.LpPower
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Energy bounds from the signed testing identity

The scalar estimates in Section 9 for the power
and reciprocal tests. The local bounds are used where the cutoff gradient
is nonzero.
-/

public section

open PDE MeasureTheory Filter Matrix
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open Truncation

private theorem aemeasurable_vecDot {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : ℕ} {v w : X → Vec d} (hv : AEMeasurable v μ) (hw : AEMeasurable w μ) :
    AEMeasurable (fun x => vecDot (v x) (w x)) μ := by
  have hc : Continuous (fun p : Vec d × Vec d => vecDot p.1 p.2) := by
    unfold vecDot
    fun_prop
  exact hc.measurable.comp_aemeasurable (hv.prodMk hw)

private theorem aemeasurable_transpose_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : ℕ} {A : X → Mat d} {v : X → Vec d} (hA : AEMeasurable A μ) (hv : AEMeasurable v μ) :
    AEMeasurable (fun x => matVecMul (A x).transpose (v x)) μ := by
  have hc : Continuous (fun p : Mat d × Vec d => matVecMul p.1.transpose p.2) := by
    unfold matVecMul
    fun_prop
  exact hc.measurable.comp_aemeasurable (hA.prodMk hv)

/-- The four-term test identity implies the integrated bound of
Section 9. This also applies to the logarithmic test of
Section 9 with constant coefficients. -/
theorem cutoff_test_energy_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : ℕ}
    {A : X → Mat d} {b v w : X → Vec d} {ξ Z γ₀ γ₁ γ₂ : X → ℝ}
    (hA : AEMeasurable A μ) (hb : AEMeasurable b μ) (hv : AEMeasurable v μ) (hw : AEMeasurable w μ)
    (hξ : AEMeasurable ξ μ) (hZ : AEMeasurable Z μ)
    (hγ₀ : AEMeasurable γ₀ μ) (hγ₁ : AEMeasurable γ₁ μ) (hγ₂ : AEMeasurable γ₂ μ)
    (hS : ∀ᵐ x ∂μ, (symmPart (A x)).PosDef)
    (hExt : ∀ᵐ x ∂μ, w x ≠ 0 →
      (1 / 2 : ℝ) * vecNormSq (v x) ≤ vecDot (v x) (matVecMul (symmPart (A x)) (v x)) ∧
      vecEuclideanNorm (matVecMul (A x) (w x)) ≤ 2 * vecEuclideanNorm (w x))
    {c m sign B : ℝ} (hc : 0 < c) (hm : 0 ≤ m) (hs : |sign| = 1)
    (hcoef₀ : ∀ᵐ x ∂μ, c ≤ sign * γ₀ x ∧ |γ₀ x| ≤ B)
    (hcoef : ∀ᵐ x ∂μ, |γ₁ x| ≤ m ∧ |γ₂ x| ≤ m) :
    let I := fun x => |ξ x| * formMagnitude (symmPart (A x)) (v x)
    let P := fun x => |Z x| * vecEuclideanNorm (w x)
    let J := fun x => |ξ x * Z x| * fluxMagnitude (A x) (b x)
    MemLp I 2 μ → MemLp P 2 μ → MemLp J 2 μ →
    (∫ x, γ₀ x * (ξ x ^ 2 * vecDot (v x) (matVecMul (symmPart (A x)) (v x))) +
      (2 * γ₁ x) * (ξ x * Z x * vecDot (w x) (matVecMul (A x).transpose (v x))) +
      γ₂ x * (ξ x ^ 2 * Z x * vecDot (b x) (v x)) +
      2 * (ξ x * Z x ^ 2 * vecDot (b x) (w x)) ∂μ) = 0 →
    (eLpNorm I 2 μ).toReal ^ 2 ≤
      128 * (m ^ 2 / c ^ 2 + 1 / c) *
        ((eLpNorm P 2 μ).toReal ^ 2 + (eLpNorm J 2 μ).toReal ^ 2) := by
  intro I P J hI hP hJ heq
  let T₀ := fun x => γ₀ x * I x ^ 2
  let T₁ := fun x => (2 * γ₁ x) * (ξ x * Z x * vecDot (w x) (matVecMul (A x).transpose (v x)))
  let T₂ := fun x => γ₂ x * (ξ x ^ 2 * Z x * vecDot (b x) (v x))
  let T₃ := fun x => 2 * (ξ x * Z x ^ 2 * vecDot (b x) (w x))
  have hI₀ : ∀ᵐ x ∂μ, 0 ≤ I x := Eventually.of_forall fun _ =>
    mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hP₀ : ∀ᵐ x ∂μ, 0 ≤ P x := Eventually.of_forall fun _ =>
    mul_nonneg (abs_nonneg _) (vecEuclideanNorm_nonneg _)
  have hJ₀ : ∀ᵐ x ∂μ, 0 ≤ J x := Eventually.of_forall fun _ =>
    mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hT₀ : Integrable T₀ μ := by
    apply (hI.integrable_sq.const_mul B).mono' (hγ₀.aestronglyMeasurable.mul
      (hI.aestronglyMeasurable.pow _))
    filter_upwards [hcoef₀] with x hx
    change ‖γ₀ x * I x ^ 2‖ ≤ B * I x ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (I x))]
    exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  have hmain : c * (eLpNorm I 2 μ).toReal ^ 2 ≤ |∫ x, T₀ x ∂μ| := by
    rw [PDE.toReal_eLpNorm_two_sq_eq_integral_sq hI, ← integral_const_mul]
    calc
      _ ≤ ∫ x, sign * T₀ x ∂μ := by
        apply integral_mono_ae (hI.integrable_sq.const_mul c) (hT₀.const_mul sign)
        filter_upwards [hcoef₀] with x hx
        change c * I x ^ 2 ≤ sign * (γ₀ x * I x ^ 2)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)
      _ = sign * ∫ x, T₀ x ∂μ := integral_const_mul _ _
      _ ≤ |sign * ∫ x, T₀ x ∂μ| := le_abs_self _
      _ = _ := by rw [abs_mul, hs, one_mul]
  have h₁ : ∀ᵐ x ∂μ, |T₁ x| ≤ 8 * m * (P x * I x) := by
    filter_upwards [hcoef, hExt] with x hx he
    have hdot := abs_diffusion_cutoff_le (A x) (v x) (w x)
      (fun hn => (he hn).1) (fun hn => (he hn).2)
    simp only [T₁, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * m * (|ξ x| * |Z x| *
          (4 * (vecEuclideanNorm (w x) * formMagnitude (symmPart (A x)) (v x)))) := by
        gcongr
        exact hx.1
      _ = _ := by dsimp only [P, I]; ring
  have h₂ : ∀ᵐ x ∂μ, |T₂ x| ≤ 8 * m * (J x * I x) := by
    filter_upwards [hcoef, hS] with x hx hs
    have hdot : |vecDot (b x) (v x)| ≤ fluxMagnitude (A x) (b x) *
        formMagnitude (symmPart (A x)) (v x) := abs_vecDot_le_formMagnitude hs (b x) (v x)
    simp only [T₂, abs_mul, abs_of_nonneg (sq_nonneg (ξ x))]
    calc
      _ ≤ m * (ξ x ^ 2 * |Z x| * (fluxMagnitude (A x) (b x) *
          formMagnitude (symmPart (A x)) (v x))) := by
        gcongr
        exact hx.2
      _ = m * (J x * I x) := by dsimp only [J, I]; rw [abs_mul, ← sq_abs (ξ x)]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
          (by exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
        linarith only [hm]
  have h₃ : ∀ᵐ x ∂μ, |T₃ x| ≤ 8 * (P x * J x) := by
    filter_upwards [hS, hExt] with x hs he
    have hdot := abs_drift_cutoff_le (A x) (b x) (w x) hs (fun hn => (he hn).2)
    simp only [T₃, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow, sq_abs]
    calc
      _ ≤ 2 * (|ξ x| * Z x ^ 2 * (2 * (vecEuclideanNorm (w x) *
          fluxMagnitude (A x) (b x)))) := by gcongr
      _ = 4 * (P x * J x) := by dsimp only [P, J]; rw [abs_mul, ← sq_abs (Z x)]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right (by norm_num)
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (vecEuclideanNorm_nonneg _))
          (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have hsq : (fun x => I x ^ 2) =ᵐ[μ]
      (fun x => ξ x ^ 2 * vecDot (v x) (matVecMul (symmPart (A x)) (v x))) := by
    filter_upwards [hS] with x hs
    have hnonneg : 0 ≤ vecDot (v x) (matVecMul (symmPart (A x)) (v x)) :=
      hs.posSemidef.dotProduct_mulVec_nonneg (v x)
    simp only [I, mul_pow, sq_abs, formMagnitude, Real.sq_sqrt hnonneg]
  have hz : ∫ x, T₀ x + T₁ x + T₂ x + T₃ x ∂μ = 0 := by
    refine (integral_congr_ae ?_).trans heq
    filter_upwards [hsq] with x hx
    dsimp only [T₀, T₁, T₂, T₃]
    rw [hx]
  have hTm₁ : AEMeasurable T₁ μ := (hγ₁.const_mul 2).mul
    ((hξ.mul hZ).mul (aemeasurable_vecDot hw (aemeasurable_transpose_mul hA hv)))
  have hTm₂ : AEMeasurable T₂ μ := hγ₂.mul (((hξ.pow_const 2).mul hZ).mul (aemeasurable_vecDot hb hv))
  have hTm₃ : AEMeasurable T₃ μ := ((hξ.mul (hZ.pow_const 2)).mul (aemeasurable_vecDot hb hw)).const_mul 2
  have henergy := tested_energy_le hI hP hJ hI₀ hP₀ hJ₀ hT₀ hTm₁.aestronglyMeasurable
    hTm₂.aestronglyMeasurable hTm₃.aestronglyMeasurable hc (by norm_num : (1 : ℝ) ≤ 8)
    hm hmain h₁ h₂ h₃ hz
  norm_num at henergy
  simpa only [one_div] using henergy

end IsotropicDrift.Foundations.HarnackCore

end
