/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.KernelTranspose
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Duality for the higher exponents of the cutoff operator
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The nonnegative real power integral is the corresponding power
of the (L^p) seminorm. -/
theorem lintegral_ofReal_abs_rpow_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ) = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private theorem eLpNorm_power_test_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hp : 2 ≤ p) :
    eLpNorm (fun x => f x * |f x| ^ (p - 2)) (ENNReal.ofReal q) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ (p - 1) := by
  have hg : AEStronglyMeasurable (fun x => f x * |f x| ^ (p - 2)) μ :=
    (hf.aemeasurable.mul
      ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).measurable.comp_aemeasurable
        hf.aemeasurable.abs)).aestronglyMeasurable
  have hq : 0 < q := hpq.symm.pos
  have h₁ : ∀ x, |f x * |f x| ^ (p - 2)| = |f x| ^ (p - 1) := by
    intro x
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    nth_rw 1 [← Real.rpow_one (|f x|)]
    rw [← Real.rpow_add_of_nonneg (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1) (sub_nonneg.mpr hp)]
    congr 1
    ring
  have hpq' : (p - 1) * q = p := by
    rw [hpq.conjugate_eq]
    field_simp [hpq.sub_one_ne_zero]
  have he : (∫⁻ x, ENNReal.ofReal (|f x * |f x| ^ (p - 2)| ^ q) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ := by
    simp_rw [h₁, ← Real.rpow_mul (abs_nonneg _), hpq']
  rw [lintegral_ofReal_abs_rpow_eq hg hq, lintegral_ofReal_abs_rpow_eq hf hpq.pos] at he
  have he' : eLpNorm (fun x => f x * |f x| ^ (p - 2)) (ENNReal.ofReal q) μ ^ q =
      (eLpNorm f (ENNReal.ofReal p) μ ^ (p - 1)) ^ q := by
    rw [← ENNReal.rpow_mul, hpq']
    exact he
  exact ((ENNReal.rpow_le_rpow_iff hq).mp he'.le).antisymm
    ((ENNReal.rpow_le_rpow_iff hq).mp he'.ge)

/-- The high-exponent estimate of a bounded cutoff follows by pairing
against the power of its own output and using the estimate of the
transpose at the conjugate exponent. -/
theorem eLpNorm_kernelIntegral_le_of_transpose {d : ℕ}
    {V : Set (Vec d)} (hV : MeasurableSet V) [IsFiniteMeasure (volumeOn V)]
    {K : Vec d → Vec d → ℝ} (hK : Measurable (Function.uncurry K)) {M : ℝ}
    (hM : ∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M) {p q : ℝ} (hpq : p.HolderConjugate q)
    (hp : 2 ≤ p) {D : ℝ≥0∞}
    (hD : ∀ g : Vec d → ℝ, Measurable g → MemLp g (ENNReal.ofReal q) (volumeOn V) →
      eLpNorm (kernelIntegral V (fun x z => K z x) g) (ENNReal.ofReal q) (volumeOn V) ≤
        D * eLpNorm g (ENNReal.ofReal q) (volumeOn V))
    {f : Vec d → ℝ} (hf : MemLp f (ENNReal.ofReal p) (volumeOn V)) :
    eLpNorm (kernelIntegral V K f) (ENNReal.ofReal p) (volumeOn V) ≤
      D * eLpNorm f (ENNReal.ofReal p) (volumeOn V) := by
  have := hpq.ennrealOfReal
  let μ := volumeOn V
  let H := kernelIntegral V K f
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hpq.lt.le
  have hq' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hpq.symm.lt.le
  have hfi : IntegrableOn f V := hf.integrable hp'
  have hH := measurable_kernelIntegral V hK hfi.aemeasurable
  have hHp : MemLp H (ENNReal.ofReal p) μ := memLp_kernelIntegral hV hK hM hfi _
  let g (x : Vec d) := H x * |H x| ^ (p - 2)
  have hgm : Measurable g :=
    hH.mul ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).measurable.comp hH.abs)
  have hg : MemLp g (ENNReal.ofReal q) μ := by
    apply (memLp_iff).mpr
    rw [eLpNorm_power_test_eq hH.aestronglyMeasurable hpq hp]
    exact ENNReal.rpow_lt_top_of_nonneg (by linarith only [hpq.lt]) hHp.eLpNorm_ne_top
  have hgi : IntegrableOn g V := hg.integrable hq'
  let G := kernelIntegral V (fun x z => K z x) g
  have hG : MemLp G (ENNReal.ofReal q) μ :=
    memLp_kernelIntegral (K := fun x z => K z x) hV (hK.comp measurable_swap)
      (fun x hx z hz => hM z hz x hx) hgi _
  let S := eLpNorm H (ENNReal.ofReal p) μ
  have he (x : Vec d) : H x * g x = |H x| ^ p := by
    dsimp only [g]
    rw [← mul_assoc, ← sq, ← sq_abs, ← Real.rpow_two, ← Real.rpow_add_of_nonneg (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hp)]
    congr 1
    ring
  have hJ : ENNReal.ofReal (∫ x in V, H x * g x) = S ^ p := by
    have hi : Integrable (fun x => H x * g x) μ := hHp.integrable_mul hg
    have h₀ : ∀ x, 0 ≤ H x * g x := fun x => (he x).symm ▸ Real.rpow_nonneg (abs_nonneg (H x)) p
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h₀)]
    simp_rw [he]
    exact lintegral_ofReal_abs_rpow_eq hH.aestronglyMeasurable hpq.pos
  have hPair := integral_kernelIntegral_mul_eq_transpose hV hK hM hfi hgi
  have hBound : S ^ p ≤ D * eLpNorm f (ENNReal.ofReal p) μ * S ^ (p - 1) := by
    rw [← hJ, hPair]
    calc
      _ ≤ ‖∫ x in V, f x * G x‖ₑ := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ eLpNorm (fun x => f x * G x) 1 μ := by
        have hi : Integrable (fun x => f x * G x) μ := hf.integrable_mul hG
        rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
        exact enorm_integral_le_lintegral_enorm _
      _ ≤ eLpNorm f (ENNReal.ofReal p) μ * eLpNorm G (ENNReal.ofReal q) μ := by
        simpa only [ENNReal.coe_one, one_mul] using
          eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := ENNReal.ofReal p)
            (q := ENNReal.ofReal q) (r := 1) (fun a b : ℝ => a * b)
            1 continuous_mul hf.aestronglyMeasurable hG.aestronglyMeasurable
            (ae_of_all _ fun _ => by simp)
      _ ≤ eLpNorm f (ENNReal.ofReal p) μ * (D * eLpNorm g (ENNReal.ofReal q) μ) :=
        mul_le_mul_right (hD g hgm hg) _
      _ = _ := by
        rw [eLpNorm_power_test_eq hH.aestronglyMeasurable hpq hp]
        ring
  change S ≤ _
  by_cases hS : S = 0
  · rw [hS]
    exact zero_le
  have hSfin : S ≠ ⊤ := hHp.eLpNorm_ne_top
  have hPfin : S ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith only [hpq.lt]) hSfin
  have hP₀ : S ^ (p - 1) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS) hSfin).ne'
  rw [show S ^ p = S ^ (1 + (p - 1)) by congr 1; ring,
    ENNReal.rpow_add _ _ hS hSfin, ENNReal.rpow_one] at hBound
  have h := mul_le_mul_left hBound (S ^ (p - 1))⁻¹
  simpa only [mul_assoc, ENNReal.mul_inv_cancel hP₀ hPfin, mul_one] using h

end IsotropicDrift.Foundations.Bogovskii
