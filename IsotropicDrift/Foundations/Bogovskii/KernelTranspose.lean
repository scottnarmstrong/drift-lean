/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.KernelL2
import IsotropicDrift.Foundations.Bogovskii.AffineL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Transposition and dual estimates for bounded kernels
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Transpose the two variables of a bounded kernel under integration. -/
theorem integral_kernelIntegral_mul_eq_transpose {d : ℕ}
    {V : Set (Vec d)} (hV : MeasurableSet V)
    {K : Vec d → Vec d → ℝ} (hK : Measurable (Function.uncurry K)) {M : ℝ}
    (hM : ∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M) {f g : Vec d → ℝ}
    (hf : IntegrableOn f V) (hg : IntegrableOn g V) :
    (∫ x in V, kernelIntegral V K f x * g x) =
      ∫ x in V, f x * kernelIntegral V (fun x z => K z x) g x := by
  let μ := volumeOn V
  have hμ : ∀ᵐ x ∂μ, x ∈ V := ae_restrict_mem hV
  have hp₁ : ∀ᵐ y : Vec d × Vec d ∂μ.prod μ, y.1 ∈ V :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae hμ
  have hp₂ : ∀ᵐ y : Vec d × Vec d ∂μ.prod μ, y.2 ∈ V :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae hμ
  have hp : ∀ᵐ y : Vec d × Vec d ∂μ.prod μ, y.1 ∈ V ∧ y.2 ∈ V := by
    filter_upwards [hp₁, hp₂] with y hy hz using ⟨hy, hz⟩
  have hInt : Integrable (fun y : Vec d × Vec d => (g y.1 * f y.2) * K y.1 y.2)
      (μ.prod μ) :=
    (hg.mul_prod hf).mul_bdd hK.aestronglyMeasurable
      (hp.mono fun y hy => by simpa only [Real.norm_eq_abs] using hM _ hy.1 _ hy.2)
  have he : (fun y : Vec d × Vec d => (g y.1 * f y.2) * K y.1 y.2) =
      fun y => K y.1 y.2 * f y.2 * g y.1 := by funext y; ring
  rw [he] at hInt
  simp_rw [kernelIntegral]
  simp_rw [← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap (f := fun x z => K x z * f z * g x) hInt]
  apply integral_congr_ae
  refine ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

/-- The squared (L^2) norm bound for a cutoff kernel also holds for
its transpose. -/
theorem lintegral_sq_kernelIntegral_transpose_le {d : ℕ}
    {V : Set (Vec d)} (hV : MeasurableSet V) [IsFiniteMeasure (volumeOn V)]
    {K : Vec d → Vec d → ℝ} (hK : Measurable (Function.uncurry K)) {M : ℝ}
    (hM : ∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M) {D : ℝ≥0∞}
    (h₂ : ∀ g : Vec d → ℝ, MemLp g 2 (volumeOn V) →
      (∫⁻ x in V, ‖kernelIntegral V K g x‖ₑ ^ 2) ≤ D * ∫⁻ x in V, ‖g x‖ₑ ^ 2)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volumeOn V)) :
    (∫⁻ x in V, ‖kernelIntegral V (fun x z => K z x) f x‖ₑ ^ 2) ≤
      D * ∫⁻ x in V, ‖f x‖ₑ ^ 2 := by
  let g := kernelIntegral V (fun x z => K z x) f
  let hKt : Measurable (Function.uncurry (fun x z => K z x)) := hK.comp measurable_swap
  let hMt (x : Vec d) (hx : x ∈ V) (z : Vec d) (hz : z ∈ V) := hM z hz x hx
  have hfi : IntegrableOn f V := hf.integrable (by norm_num)
  have hg : MemLp g 2 (volumeOn V) := memLp_kernelIntegral hV hKt hMt hfi 2
  have hgi : IntegrableOn g V := hg.integrable (by norm_num)
  have hKg : MemLp (kernelIntegral V K g) 2 (volumeOn V) :=
    memLp_kernelIntegral hV hK hM hgi 2
  let f₂ := eLpNorm f 2 (volumeOn V)
  let g₂ := eLpNorm g 2 (volumeOn V)
  let u₂ := eLpNorm (kernelIntegral V K g) 2 (volumeOn V)
  have hPair := integral_kernelIntegral_mul_eq_transpose hV hK hM hgi hfi
  have hG : (∫ x in V, g x * g x) = ∫ x in V, kernelIntegral V K g x * f x := hPair.symm
  have hSq : ENNReal.ofReal (∫ x in V, g x * g x) = g₂ ^ 2 := by
    have hi : Integrable (fun x => g x * g x) (volumeOn V) := hg.integrable_mul hg
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => mul_self_nonneg (g x))]
    rw [← lintegral_enorm_sq_eq_eLpNorm_sq hg.aestronglyMeasurable]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
  have hH : g₂ ^ 2 ≤ u₂ * f₂ := by
    rw [← hSq, hG]
    calc
      _ ≤ ‖∫ x in V, kernelIntegral V K g x * f x‖ₑ := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ eLpNorm (fun x => kernelIntegral V K g x * f x) 1 (volumeOn V) := by
        have hi : Integrable (fun x => kernelIntegral V K g x * f x) (volumeOn V) :=
          hKg.integrable_mul hf
        rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
        exact enorm_integral_le_lintegral_enorm _
      _ ≤ u₂ * f₂ := by
        simpa only [ENNReal.coe_one, one_mul] using
          eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1)
            (fun a b : ℝ => a * b) 1 continuous_mul hKg.aestronglyMeasurable
            hf.aestronglyMeasurable (ae_of_all _ fun _ => by simp)
  have hBound := h₂ g hg
  rw [lintegral_enorm_sq_eq_eLpNorm_sq hKg.aestronglyMeasurable,
    lintegral_enorm_sq_eq_eLpNorm_sq hg.aestronglyMeasurable] at hBound
  change u₂ ^ 2 ≤ D * g₂ ^ 2 at hBound
  rw [lintegral_enorm_sq_eq_eLpNorm_sq hg.aestronglyMeasurable,
    lintegral_enorm_sq_eq_eLpNorm_sq hf.aestronglyMeasurable]
  change g₂ ^ 2 ≤ D * f₂ ^ 2
  by_cases h0 : g₂ = 0
  · simp [h0]
  have hCross : g₂ ^ 2 * g₂ ^ 2 ≤ g₂ ^ 2 * (D * f₂ ^ 2) := by
    calc
      _ = (g₂ ^ 2) ^ 2 := (pow_two _).symm
      _ ≤ (u₂ * f₂) ^ 2 := pow_le_pow_left' hH 2
      _ = u₂ ^ 2 * f₂ ^ 2 := mul_pow _ _ _
      _ ≤ (D * g₂ ^ 2) * f₂ ^ 2 := mul_le_mul_left hBound _
      _ = _ := by ring
  have hInv := mul_le_mul_right hCross ((g₂ ^ 2)⁻¹)
  simpa only [ENNReal.inv_mul_cancel_left (pow_ne_zero _ h0)
    (ENNReal.pow_ne_top (show g₂ ≠ ⊤ from hg.eLpNorm_ne_top))] using hInv

end IsotropicDrift.Foundations.Bogovskii
