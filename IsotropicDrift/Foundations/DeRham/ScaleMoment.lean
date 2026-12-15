/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.RestrictedVolume
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Algebra.Order.Field.Pointwise

/-!
# The scale moment for the mean-zero kernel bound

In the derivative estimate the Fourier transform of a smooth mean-zero
profile has a factor bounded by the minimum of the frequency and its
reciprocal. This envelope has a uniform moment in logarithmic ray time.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.DeRham

private theorem integral_min_one_inv_sq :
    (∫ u in Ioi (0 : ℝ), min 1 (u ^ 2)⁻¹) = 2 := by
  have hsmall : Set.EqOn (fun u : ℝ => min 1 (u ^ 2)⁻¹) (fun _ => 1) (Ioc 0 1) := by
    intro u hu
    have hu₀ := (mem_Ioc.mp hu).1
    have hu₁ := (mem_Ioc.mp hu).2
    change min (1 : ℝ) (u ^ 2)⁻¹ = 1
    rw [min_eq_left]
    exact (one_le_inv₀ (by positivity)).2 (by nlinarith only [hu₀, hu₁, mul_le_mul_of_nonneg_left hu₁ hu₀.le])
  have hlarge : Set.EqOn (fun u : ℝ => min 1 (u ^ 2)⁻¹) (fun u => u ^ (-(2 : ℝ))) (Ioi 1) := by
    intro u hu
    have hu₁ : 1 < u := hu
    have h := zero_lt_one.trans hu₁
    change min (1 : ℝ) (u ^ 2)⁻¹ = u ^ (-(2 : ℝ))
    rw [Real.rpow_neg h.le, Real.rpow_two, min_eq_right]
    exact (inv_le_one₀ (by positivity)).2 (one_le_pow₀ hu₁.le)
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) := integrable_const 1
  have ht : IntegrableOn (fun u : ℝ => u ^ (-(2 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hU : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext u
    constructor
    · rintro (hu | hu)
      · exact hu.1
      · exact zero_lt_one.trans hu
    · intro hu
      exact (le_or_gt u 1).elim (fun h => Or.inl ⟨hu, h⟩) Or.inr
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂
  rw [← hU, setIntegral_union hd measurableSet_Ioi
    (hc.congr_fun hsmall.symm measurableSet_Ioc) (ht.congr_fun hlarge.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc hsmall, setIntegral_congr_fun measurableSet_Ioi hlarge,
    setIntegral_const, measureReal_def, Real.volume_Ioc,
    integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) zero_lt_one]
  norm_num

/-- The envelope of a first-order zero at the origin and inverse-linear decay
at infinity has logarithmic scale integral at most two, uniformly in the
frequency magnitude. -/
theorem lintegral_scale_envelope_le_two {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t⁻¹ * min (t * a) (t * a)⁻¹)) ≤ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      t⁻¹ * min (t * a) (t * a)⁻¹ = a * min 1 ((a * t) ^ 2)⁻¹ := by
    change 0 < t at ht
    rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr ht.le), mul_min_of_nonneg _ _ ha.le]
    congr 1
    · field_simp
    · field_simp
  have hint : (∫ t in Ioi (0 : ℝ), a * min 1 ((a * t) ^ 2)⁻¹) = 2 := by
    rw [integral_const_mul]
    have h := Measure.setIntegral_comp_smul_of_pos volume (fun u : ℝ => min 1 (u ^ 2)⁻¹)
      (Ioi (0 : ℝ)) ha
    rw [LinearOrderedField.smul_Ioi ha, mul_zero, Module.finrank_self, pow_one] at h
    change (∫ t in Ioi (0 : ℝ), min 1 ((a * t) ^ 2)⁻¹) = _ at h
    rw [h, integral_min_one_inv_sq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hfi : IntegrableOn (fun t : ℝ => a * min 1 ((a * t) ^ 2)⁻¹) (Ioi 0) := by
    by_contra hbad
    rw [integral_undef hbad] at hint
    norm_num at hint
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
    congrArg ENNReal.ofReal (hpoint t ht)), ← ofReal_integral_eq_lintegral_ofReal hfi]
  · rw [hint, ENNReal.ofReal_ofNat]
  · exact ae_of_all _ fun _ => mul_nonneg ha.le (le_min zero_le_one (by positivity))

end IsotropicDrift.Foundations.DeRham
