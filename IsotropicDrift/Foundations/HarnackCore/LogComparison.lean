/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IsotropicDrift.Foundations.HarnackTools.BombieriGiusti

/-!
# From two mean bounds to logarithmic comparison

The Bombieri–Giusti application and the comparison at radius `1/2` in
Section 9.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

/-- Step 6, Section 9. For the normalised positive function `u`, the
two Moser bounds and the logarithmic mean bound give a uniform log comparison. -/
theorem log_comparison_of_moser_and_log_mean {Cs ν c₁ c₂ Cl : ℝ}
    (hCs : 0 < Cs) (hν : 0 < ν) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) (V : ℝ → Set X)
        (u : X → ℝ) (m : ℝ),
        (∀ σ, 1 / 2 ≤ σ → σ ≤ 2 / 3 → MeasurableSet (V σ)) →
        (∀ σ σ', 1 / 2 ≤ σ → σ ≤ σ' → σ' ≤ 2 / 3 → V σ ⊆ V σ') →
        (∀ σ, 1 / 2 ≤ σ → σ ≤ 2 / 3 → c₁ ≤ μ.real (V σ) ∧ μ.real (V σ) ≤ c₂) →
        Measurable u → (∀ x, 0 < u x) →
        IntegrableOn u (V (2 / 3)) μ → IntegrableOn (fun x => (u x)⁻¹) (V (2 / 3)) μ →
        (∀ σ σ', 1 / 2 ≤ σ → σ < σ' → σ' ≤ 2 / 3 → ∀ α : ℝ, 0 < α → α ≤ 1 →
          (∀ᵐ x ∂μ, x ∈ V σ → u x ≤
            (Cs * (σ' - σ) ^ (-ν)) ^ (1 / α) * (⨍ y in V σ', u y ^ α ∂μ) ^ (1 / α)) ∧
          (∀ᵐ x ∂μ, x ∈ V σ → (u x)⁻¹ ≤
            (Cs * (σ' - σ) ^ (-ν)) ^ (1 / α) *
              (⨍ y in V σ', (u y)⁻¹ ^ α ∂μ) ^ (1 / α))) →
        (⨍ x in V (2 / 3), |Real.log (u x) - m| ∂μ) ≤ Cl →
        ∀ᵐ x ∂μ.restrict (V (1 / 2)), ∀ᵐ y ∂μ.restrict (V (1 / 2)),
          Real.log (u x) - Real.log (u y) ≤ C := by
  obtain ⟨Cb, hCb, hBG⟩ := bombieri_giusti_paper (a := 0.55) (b := 2 / 3)
    (Cl := Cl) (c₂ := c₂) (by norm_num) hν hCs hc₁
  let A := Cs * (0.55 - 1 / 2) ^ (-ν)
  have hA : 0 < A := mul_pos hCs (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨Real.log (max 1 (A ^ 2 * Cb)), Real.log_nonneg (le_max_left _ _), ?_⟩
  intro X _ μ V u m hVm hmono hvol hu hpos hui hui' hmoser hlog
  have hmean := hBG μ V u m
    (fun σ hσ => hVm σ ((by norm_num : (1 / 2 : ℝ) ≤ 0.55).trans hσ))
    (fun σ σ' hσ => hmono σ σ' ((by norm_num : (1 / 2 : ℝ) ≤ 0.55).trans hσ))
    (fun σ hσ => hvol σ ((by norm_num : (1 / 2 : ℝ) ≤ 0.55).trans hσ))
    hu hpos hui hui'
    (fun σ σ' hσ hσσ' hσ' α hα hα₂ =>
      hmoser σ σ' ((by norm_num : (1 / 2 : ℝ) ≤ 0.55).trans hσ) hσσ' hσ' α hα
        (hα₂.trans (by norm_num))) hlog
  have huv := hmoser (1 / 2) 0.55 le_rfl (by norm_num) (by norm_num) 1 zero_lt_one le_rfl
  have hVhalf := hVm (1 / 2) le_rfl (by norm_num)
  have hupper : ∀ᵐ x ∂μ.restrict (V (1 / 2)), u x ≤ A * (⨍ y in V 0.55, u y ∂μ) := by
    simpa only [one_div_one, Real.rpow_one] using (ae_restrict_iff' hVhalf).mpr huv.1
  have hlower : ∀ᵐ x ∂μ.restrict (V (1 / 2)), (u x)⁻¹ ≤ A * (⨍ y in V 0.55, (u y)⁻¹ ∂μ) := by
    simpa only [one_div_one, Real.rpow_one] using (ae_restrict_iff' hVhalf).mpr huv.2
  filter_upwards [hupper] with x hx
  filter_upwards [hlower] with y hy
  have hxy : 0 < u x * (u y)⁻¹ := mul_pos (hpos x) (inv_pos.mpr (hpos y))
  have hm : 0 ≤ A * (⨍ y in V 0.55, (u y)⁻¹ ∂μ) :=
    (inv_pos.mpr (hpos y)).le.trans hy
  have hprod : u x * (u y)⁻¹ ≤ max 1 (A ^ 2 * Cb) := calc
    _ ≤ (A * (⨍ z in V 0.55, u z ∂μ)) * (A * (⨍ z in V 0.55, (u z)⁻¹ ∂μ)) :=
      mul_le_mul hx hy (inv_pos.mpr (hpos y)).le ((hpos x).le.trans hx)
    _ = A ^ 2 * ((⨍ z in V 0.55, u z ∂μ) * (⨍ z in V 0.55, (u z)⁻¹ ∂μ)) := by ring
    _ ≤ A ^ 2 * Cb := mul_le_mul_of_nonneg_left hmean (sq_nonneg A)
    _ ≤ _ := le_max_right _ _
  have hh := Real.log_le_log hxy hprod
  rwa [Real.log_mul (hpos x).ne' (inv_ne_zero (hpos y).ne'), Real.log_inv, ← sub_eq_add_neg] at hh

end IsotropicDrift.Foundations.HarnackCore

end
