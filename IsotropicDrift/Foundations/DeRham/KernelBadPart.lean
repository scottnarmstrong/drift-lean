/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.BoundedKernel

/-!
# Absolute exterior control on a mean-zero bad part

Hörmander control of kernel differences gives the integrated
estimate of a Calderón–Zygmund bad part.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Integrating a mean-zero input on an exterior observation set costs at
most the kernel's integrated difference bound times the input (L^1) mass. -/
theorem lintegral_kernelIntegral_le_of_mean_zero {d : ℕ}
    {K : Vec d → Vec d → ℝ} (hK : Measurable (Function.uncurry K))
    {B : ℝ} (hB : ∀ x y, |K x y| ≤ B) {f : Vec d → ℝ} (hf : Integrable f)
    (hmean : ∫ y, f y = 0) {Q D : Set (Vec d)} (hfs : ∀ y ∉ Q, f y = 0)
    (c : Vec d) {A : ℝ≥0∞}
    (hH : ∀ y ∈ Q, (∫⁻ x in D, ‖K x y - K x c‖ₑ) ≤ A) :
    (∫⁻ x in D, ‖kernelIntegral K f x‖ₑ) ≤ A * ∫⁻ y, ‖f y‖ₑ := by
  let μ := (volume : Measure (Vec d)).restrict D
  let G := fun p : Vec d × Vec d => ‖K p.1 p.2 - K p.1 c‖ₑ * ‖f p.2‖ₑ
  have hG : AEMeasurable G (μ.prod volume) := by
    have hKc : Measurable (fun p : Vec d × Vec d => K p.1 c) :=
      hK.comp (measurable_fst.prodMk measurable_const)
    exact (hK.sub hKc).enorm.aemeasurable.mul hf.aestronglyMeasurable.enorm.comp_snd
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, G (x, y) ∂volume ∂μ := by
      apply lintegral_mono
      intro x
      change ‖kernelIntegral K f x‖ₑ ≤ ∫⁻ y, G (x, y)
      rw [kernelIntegral_eq_integral_sub_const hK hB hf hmean]
      simpa only [G, enorm_mul] using
        enorm_integral_le_lintegral_enorm (fun y => (K x y - K x c) * f y)
    _ = ∫⁻ y, (∫⁻ x, ‖K x y - K x c‖ₑ ∂μ) * ‖f y‖ₑ := by
      rw [lintegral_lintegral_swap (f := fun x y => G (x, y)) hG]
      apply lintegral_congr
      intro y
      have hKy : Measurable (fun x => ‖K x y - K x c‖ₑ) :=
        ((hK.comp (measurable_id.prodMk measurable_const)).sub
          (hK.comp (measurable_id.prodMk measurable_const))).enorm
      change (∫⁻ x, ‖K x y - K x c‖ₑ * ‖f y‖ₑ ∂μ) = _
      exact lintegral_mul_const _ hKy
    _ ≤ _ := by
      rw [← lintegral_const_mul'' _ hf.aestronglyMeasurable.enorm]
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ Q
      · exact mul_le_mul_left (hH y hy) _
      · simp only [hfs y hy, enorm_zero, mul_zero, le_refl]

end IsotropicDrift.Foundations.DeRham
