/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackTools.Constants
public import Mathlib.MeasureTheory.Integral.Average
import IsotropicDrift.Foundations.HarnackCore.Moser
import IsotropicDrift.Foundations.HarnackCore.LogComparison
import IsotropicDrift.Foundations.HarnackTools.BGMeans

/-!
# Comparison for the regularized solution

The normalization (u=h^{1/Θ}), Moser iteration for both signs, and
the logarithmic readout in Section 9.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

/-- The recurrence and the logarithmic mean for a strictly positive regularization
give the pairwise log comparison of Section 9. -/
theorem comparison_of_recurrence {κ C₀ c₁ c₂ Cl : ℝ}
    (hκ : 1 < κ) (hκ₂ : κ ≤ 2) (hC₀ : 1 ≤ C₀) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
        (V : ℝ → Set X) (h : X → ℝ) (ηE ηI : ℝ), 0 ≤ ηE → 0 ≤ ηI →
        let Θ := 1 + ηE + ηI
        Measurable h → (∀ x, 0 < h x) →
        (∃ a : ℝ, 0 < a ∧ ∀ᵐ x ∂μ, a ≤ h x) →
        IntegrableOn h (V (2 / 3)) μ →
        (∀ σ, 1 / 2 ≤ σ → σ ≤ 2 / 3 → MeasurableSet (V σ)) →
        (∀ σ σ', 1 / 2 ≤ σ → σ ≤ σ' → σ' ≤ 2 / 3 → V σ ⊆ V σ') →
        (∀ σ, 1 / 2 ≤ σ → σ ≤ 2 / 3 → c₁ ≤ μ.real (V σ) ∧ μ.real (V σ) ≤ c₂) →
        (∀ σ σ' t : ℝ, 1 / 2 ≤ σ → σ < σ' → σ' ≤ 2 / 3 → t ≠ 0 → t ≠ 1 →
          (∫⁻ x in V σ, ENNReal.ofReal (h x ^ (κ * t)) ∂μ) ^ (1 / κ) ≤
            ENNReal.ofReal (C₀ * ((1 + harnackBigM t) / (σ' - σ) ^ 2 +
              (harnackBigM t * ηE ^ 2) ^ 3 + (harnackBigM t * ηI ^ 2) ^ 2)) *
              ∫⁻ x in V σ', ENNReal.ofReal (h x ^ t) ∂μ) →
        (∃ m : ℝ, (⨍ x in V (2 / 3), |Real.log (h x) - m| ∂μ) ≤ Cl * Θ) →
        ∀ᵐ x ∂μ.restrict (V (1 / 2)), ∀ᵐ y ∂μ.restrict (V (1 / 2)),
          Real.log (h x) - Real.log (h y) ≤ C * Θ := by
  obtain ⟨Cs, ν, hCs, hν, hM⟩ := moser_of_power_recurrence (M := c₂) hκ hκ₂ hC₀
  obtain ⟨C, hC, hcomp⟩ := log_comparison_of_moser_and_log_mean (c₂ := c₂) (Cl := Cl) hCs hν hc₁
  refine ⟨C, hC, ?_⟩
  intro X _ μ _ V h ηE ηI hηE hηI Θ hh hpos ha hhInt hVm hmono hvol hrec hlog
  obtain ⟨a, ha, hfloor⟩ := ha
  obtain ⟨m, hm⟩ := hlog
  have hΘ₁ : 1 ≤ Θ := by dsimp only [Θ]; linarith only [hηE, hηI]
  have hΘ₀ := zero_lt_one.trans_le hΘ₁
  have hs : 0 < Θ⁻¹ := inv_pos.mpr hΘ₀
  let u := fun x => h x ^ Θ⁻¹
  have hu : Measurable u := hh.pow_const _
  have hu₀ x : 0 < u x := Real.rpow_pos_of_pos (hpos x) _
  have hui : IntegrableOn u (V (2 / 3)) μ :=
    integrableOn_rpow_le_one hh hpos hhInt hs (inv_le_one_of_one_le₀ hΘ₁)
  have hui' : IntegrableOn (fun x => (u x)⁻¹) (V (2 / 3)) μ := by
    apply (integrable_const ((a ^ Θ⁻¹ : ℝ)⁻¹)).integrableOn.mono' hu.inv.aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae hfloor] with x hx
    change ‖(u x)⁻¹‖ ≤ _
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hu₀ x).le)]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hx hs.le)
  have hscale (x : X) : Real.log (u x) = Θ⁻¹ * Real.log (h x) := Real.log_rpow (hpos x) _
  have hneg (x : X) : h x ^ (-Θ⁻¹) = (u x)⁻¹ := Real.rpow_neg (hpos x).le _
  have huLog : (⨍ x in V (2 / 3), |Real.log (u x) - Θ⁻¹ * m| ∂μ) ≤ Cl := by
    have hpt : (fun x => |Real.log (u x) - Θ⁻¹ * m|) =
        (fun x => Θ⁻¹ * |Real.log (h x) - m|) := by
      funext x
      rw [hscale, ← mul_sub, abs_mul, abs_of_pos hs]
    rw [hpt, setAverage_eq, smul_eq_mul, integral_const_mul, mul_left_comm]
    rw [setAverage_eq, smul_eq_mul] at hm
    exact (mul_le_mul_of_nonneg_left hm hs.le).trans_eq (by rw [mul_comm Cl Θ, ← mul_assoc,
      inv_mul_cancel₀ hΘ₀.ne', one_mul])
  have hread := hcomp μ V u (Θ⁻¹ * m) hVm hmono hvol hu hu₀ hui hui' ?_ huLog
  · filter_upwards [hread] with x hx
    filter_upwards [hx] with y hy
    rw [hscale, hscale, ← mul_sub, inv_mul_eq_div] at hy
    exact (div_le_iff₀ hΘ₀).mp hy
  · intro σ σ' hσ hσσ' hσ' α hα hα₁
    have hsub := hmono σ' (2 / 3) (hσ.trans hσσ'.le) hσ' le_rfl
    have hM' := hvol σ' (hσ.trans hσσ'.le) hσ'
    have hp x : h x ^ (Θ⁻¹ * α) = u x ^ α := Real.rpow_mul (hpos x).le _ _
    have hn x : h x ^ (-Θ⁻¹ * α) = (u x)⁻¹ ^ α := by
      rw [Real.rpow_mul (hpos x).le, hneg]
    have hpInt : IntegrableOn (fun x => h x ^ (Θ⁻¹ * α)) (V σ') μ := by
      simp only [hp]
      exact integrableOn_rpow_le_one hu hu₀ (hui.mono_set hsub) hα hα₁
    have hnInt : IntegrableOn (fun x => h x ^ (-Θ⁻¹ * α)) (V σ') μ := by
      simp only [hn]
      exact integrableOn_rpow_le_one hu.inv (fun x => inv_pos.mpr (hu₀ x)) (hui'.mono_set hsub) hα hα₁
    constructor
    · have hh' : ∀ᵐ x ∂μ, x ∈ V σ → h x ^ Θ⁻¹ ≤
          (Cs * (σ' - σ) ^ (-ν)) ^ (1 / α) *
            (⨍ y in V σ', h y ^ (Θ⁻¹ * α) ∂μ) ^ (1 / α) :=
        hM μ V h ηE ηI hηE hηI hh hpos hmono hrec false σ σ' α hσ hσσ' hσ' hα hα₁
          (measure_ne_top _ _) hM'.2 hpInt
      simpa only [hp] using hh'
    · have hh' : ∀ᵐ x ∂μ, x ∈ V σ → h x ^ (-Θ⁻¹) ≤
          (Cs * (σ' - σ) ^ (-ν)) ^ (1 / α) *
            (⨍ y in V σ', h y ^ (-Θ⁻¹ * α) ∂μ) ^ (1 / α) :=
        hM μ V h ηE ηI hηE hηI hh hpos hmono hrec true σ σ' α hσ hσσ' hσ' hα hα₁
          (measure_ne_top _ _) hM'.2 hnInt
      simpa only [hn, hneg] using hh'

end IsotropicDrift.Foundations.HarnackCore

end
