/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.CappedLimit

/-!
# The recurrence for either exponent sign

The auxiliary cap is removed only on the branch (t>1) in
Section 9.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

/-- The two branches of the recurrence `e.harnack.rec`. -/
theorem power_recurrence_of_tests {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {a t κ : ℝ} (ha : 0 < a) (ht : t ≠ 1) (hκ : 0 < κ) {h : X → ℝ}
    (hμ : AEMeasurable h μ) (hν : AEMeasurable h ν)
    (hfloorμ : ∀ᵐ x ∂μ, a ≤ h x) (hfloorν : ∀ᵐ x ∂ν, a ≤ h x)
    (h₂ : (∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂ν) ≠ ⊤) {C : ℝ≥0∞} (hC : C ≠ 0) (hCfin : C ≠ ⊤)
    (hcap : ∀ N : ℝ, a < N →
      (∫⁻ x, ENNReal.ofReal (testZ t N (h x) ^ 2) ^ κ ∂μ) ^ (1 / κ) ≤
        C * ∫⁻ x, ENNReal.ofReal (testZ t N (h x) ^ 2) ∂ν) :
    (∫⁻ x, ENNReal.ofReal (h x ^ (κ * t)) ∂μ) ^ (1 / κ) ≤ C * ∫⁻ x, ENNReal.ofReal (h x ^ t) ∂ν := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · let N := a + 1
    have hN : a < N := lt_add_one a
    have hpow (x : X) (hx : 0 < h x) : testZ t N (h x) ^ 2 = h x ^ t := by
      rw [testZ, ite_eq_left hlt, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      congr 1
      push_cast
      ring
    have hleft :
        (∫⁻ x, ENNReal.ofReal (testZ t N (h x) ^ 2) ^ κ ∂μ) =
          ∫⁻ x, ENNReal.ofReal (h x ^ (κ * t)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hfloorμ] with x hx
      have hh := ha.trans_le hx
      rw [hpow x hh, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hh.le _) hκ.le,
        ← Real.rpow_mul hh.le, mul_comm t κ]
    have hright :
        (∫⁻ x, ENNReal.ofReal (testZ t N (h x) ^ 2) ∂ν) =
          ∫⁻ x, ENNReal.ofReal (h x ^ t) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hfloorν] with x hx
      rw [hpow x (ha.trans_le hx)]
    simpa only [hleft, hright] using hcap N hN
  · exact power_recurrence_of_capped ha hgt hκ hμ hν hfloorμ hfloorν h₂ hC hCfin hcap

end IsotropicDrift.Foundations.HarnackCore

end
