/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.RestrictedVolume
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integral operators with a bounded measurable kernel

The positively truncated kernel of the skew potentials acts by absolutely convergent
integrals. The statements here also apply to its transposed kernel.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The action of a real scalar kernel on an integrable input. -/
@[expose] noncomputable def kernelIntegral {d : ℕ} (K : Vec d → Vec d → ℝ)
    (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ y, K x y * f y

/-- Absolute convergence in each section of a bounded measurable kernel. -/
theorem integrable_kernel_mul {d : ℕ} {K : Vec d → Vec d → ℝ}
    (hK : Measurable (Function.uncurry K)) {B : ℝ} (hB : ∀ x y, |K x y| ≤ B)
    {f : Vec d → ℝ} (hf : Integrable f) (x : Vec d) :
    Integrable (fun y => K x y * f y) := by
  have hm : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
  apply (hf.norm.const_mul B).mono' (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact ae_of_all _ fun y => by
    change ‖K x y * f y‖ ≤ B * ‖f y‖
    rw [norm_mul, Real.norm_eq_abs (K x y)]
    exact mul_le_mul_of_nonneg_right (hB x y) (norm_nonneg _)

/-- Kernel integrals of almost-everywhere equal inputs coincide pointwise. -/
theorem kernelIntegral_congr_ae {d : ℕ} {K : Vec d → Vec d → ℝ}
    {f g : Vec d → ℝ} (h : f =ᵐ[volume] g) :
    kernelIntegral K f = kernelIntegral K g := by
  funext x
  exact integral_congr_ae (h.mono fun y hy => congrArg (K x y * ·) hy)

/-- Jointly measurable kernels give measurable kernel integrals on Borel inputs. -/
theorem measurable_kernelIntegral {d : ℕ} {K : Vec d → Vec d → ℝ}
    (hK : Measurable (Function.uncurry K)) {f : Vec d → ℝ} (hf : Measurable f) :
    Measurable (kernelIntegral K f) := by
  have hm : Measurable (fun p : Vec d × Vec d => K p.1 p.2 * f p.2) :=
    hK.mul (hf.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Kernel integrals are measurable even if an input is only integrable as
a Lebesgue representative. -/
theorem measurable_kernelIntegral_of_integrable {d : ℕ} {K : Vec d → Vec d → ℝ}
    (hK : Measurable (Function.uncurry K)) {f : Vec d → ℝ} (hf : Integrable f) :
    Measurable (kernelIntegral K f) := by
  let g := hf.aemeasurable.mk f
  have he : f =ᵐ[volume] g := hf.aemeasurable.ae_eq_mk
  rw [kernelIntegral_congr_ae he]
  exact measurable_kernelIntegral hK hf.aemeasurable.measurable_mk

/-- Kernel integrals commute with addition of integrable inputs. -/
theorem kernelIntegral_add {d : ℕ} {K : Vec d → Vec d → ℝ}
    (hK : Measurable (Function.uncurry K)) {B : ℝ} (hB : ∀ x y, |K x y| ≤ B)
    {f g : Vec d → ℝ} (hf : Integrable f) (hg : Integrable g) (x : Vec d) :
    kernelIntegral K (fun y => f y + g y) x =
      kernelIntegral K f x + kernelIntegral K g x := by
  simp only [kernelIntegral, mul_add]
  exact integral_add (integrable_kernel_mul hK hB hf x) (integrable_kernel_mul hK hB hg x)

/-- Compare a kernel section with its value at a fixed source point when
the input has zero integral. -/
theorem kernelIntegral_eq_integral_sub_const {d : ℕ} {K : Vec d → Vec d → ℝ}
    (hK : Measurable (Function.uncurry K)) {B : ℝ} (hB : ∀ x y, |K x y| ≤ B)
    {f : Vec d → ℝ} (hf : Integrable f) (hmean : ∫ y, f y = 0) (x c : Vec d) :
    kernelIntegral K f x = ∫ y, (K x y - K x c) * f y := by
  simp only [kernelIntegral, sub_mul]
  rw [integral_sub (integrable_kernel_mul hK hB hf x) (hf.const_mul (K x c)),
    integral_const_mul, hmean, mul_zero, sub_zero]

/-- If the inputs have summable (L^1) mass, a bounded kernel commutes with
their pointwise sum. -/
theorem kernelIntegral_tsum {d : ℕ} {ι : Type*} [Countable ι]
    {K : Vec d → Vec d → ℝ} (hK : Measurable (Function.uncurry K))
    {B : ℝ} (hB : ∀ x y, |K x y| ≤ B) {f : ι → Vec d → ℝ}
    (hf : ∀ i, Integrable (f i)) (hs : (tsum fun i => ∫⁻ y, ‖f i y‖ₑ) < ⊤) (x : Vec d) :
    kernelIntegral K (fun y => tsum fun i => f i y) x =
      tsum fun i => kernelIntegral K (f i) x := by
  let G : ι → Vec d → ℝ := fun i y => K x y * f i y
  have hm (i : ι) : AEStronglyMeasurable (G i) volume :=
    (integrable_kernel_mul hK hB (hf i) x).aestronglyMeasurable
  have hbound (i : ι) : (∫⁻ y, ‖G i y‖ₑ) ≤ ENNReal.ofReal B * ∫⁻ y, ‖f i y‖ₑ := by
    rw [← lintegral_const_mul'' _ (hf i).aestronglyMeasurable.enorm]
    refine lintegral_mono fun y => ?_
    have hk : ‖K x y‖ₑ ≤ ENNReal.ofReal B := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hB x y)
    change ‖K x y * f i y‖ₑ ≤ ENNReal.ofReal B * ‖f i y‖ₑ
    rw [enorm_mul]
    exact mul_le_mul_left hk _
  have hb : (tsum fun i => ∫⁻ y, ‖G i y‖ₑ) < ⊤ := by
    refine (ENNReal.tsum_le_tsum hbound).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs
  have h := integral_tsum hm hb.ne
  change (∫ y, tsum fun i => K x y * f i y) = _ at h
  simp_rw [tsum_mul_left] at h
  exact h

end IsotropicDrift.Foundations.DeRham
