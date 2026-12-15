/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PDEFoundation.Analysis.Inequalities.Bombieri.Abstract
import IsotropicDrift.Foundations.HarnackTools.BGReverseHolder
import IsotropicDrift.Foundations.HarnackTools.BGMeans

/-! # Bombieri–Giusti on a probability space, for one positive function

Core step of the adapter for Section 9: one positive function `w`, a probability
measure `ρ`, nested sets `V σ` (`a ≤ σ ≤ b`), bounds on the means, and a one-sided logarithmic tail
for `log w + s` give `∫_{V a} w ≤ e^{-s} G`, with `G` the constant of EllipticRegularityLean's `bombieri_giusti`.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The constant `c` handed to `bombieri_giusti`. -/
@[expose] noncomputable def bgConst (a b γ Cs c0 Cl : ℝ) : ℝ :=
  max 1 (max Cl (Cs / c0 * (2 * (b - a)) ^ (-γ)))

/-- The bound of the Bombieri–Giusti lemma in these variables. -/
@[expose] noncomputable def bgBound (a b γ Cs c0 Cl : ℝ) : ℝ :=
  PDE.Bombieri.giustiConst (1 / 2) 1 (bgConst a b γ Cs c0 Cl) γ

/-- The sup bound of the paper turned into the `eLpNorm` reverse Hölder inequality of EllipticRegularityLean, for one
pair of parameters. -/
theorem rh_step (ρ : Measure X) [IsProbabilityMeasure ρ] {S T : Set X} (hS : MeasurableSet S)
    (hST : S ⊆ T) {w : X → ℝ} (hw : Measurable w) (hpos : ∀ x, 0 < w x)
    (hint : IntegrableOn w T ρ) {K c0 α : ℝ} (hK : 0 < K) (hc0 : 0 < c0) (hT : c0 ≤ ρ.real T)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hsup : ∀ᵐ x ∂ρ, x ∈ S → w x ≤ K ^ (1 / α) * (⨍ y in T, w y ^ α ∂ρ) ^ (1 / α)) :
    eLpNorm w 1 (ρ.restrict S) ≤
      ENNReal.ofReal ((K / c0) ^ (1 / α - 1)) * eLpNorm w (ENNReal.ofReal α) (ρ.restrict T) := by
  refine eLpNorm_one_le_of_sup ρ hS hST hw hpos (div_pos hK hc0) hα0 hα1 ?_
  filter_upwards [hsup] with x hx hxS
  have h1 := ENNReal.ofReal_le_ofReal (hx hxS)
  have hmean := ofReal_mean_rpow_le hw hpos hint hα0 hα1 hc0 hT
  have hm0 : 0 ≤ ⨍ y in T, w y ^ α ∂ρ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun x => Real.rpow_nonneg (hpos x).le _)
  calc ENNReal.ofReal (w x) ≤ ENNReal.ofReal (K ^ (1 / α) *
        (⨍ y in T, w y ^ α ∂ρ) ^ (1 / α)) := h1
    _ = ENNReal.ofReal (K ^ (1 / α)) * ENNReal.ofReal ((⨍ y in T, w y ^ α ∂ρ) ^ (1 / α)) :=
        ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _)
    _ ≤ ENNReal.ofReal (K ^ (1 / α)) * (ENNReal.ofReal (c0⁻¹ ^ (1 / α)) *
        eLpNorm w (ENNReal.ofReal α) (ρ.restrict T)) := by gcongr
    _ = ENNReal.ofReal (K / c0) ^ (1 / α) * eLpNorm w (ENNReal.ofReal α) (ρ.restrict T) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _), ← Real.mul_rpow hK.le
          (inv_nonneg.mpr hc0.le), ← div_eq_mul_inv K c0, ENNReal.ofReal_rpow_of_pos (by positivity)]

/-- **Bombieri–Giusti, one function** (probability space). -/
theorem bg_core (ρ : Measure X) [IsProbabilityMeasure ρ] (V : ℝ → Set X)
    {a b γ Cs c0 Cl : ℝ} (hab : a < b) (hγ : 0 < γ) (hCs : 0 < Cs) (hc0 : 0 < c0)
    (hVm : ∀ σ, a ≤ σ → σ ≤ b → MeasurableSet (V σ))
    (hVmono : ∀ σ σ', a ≤ σ → σ ≤ σ' → σ' ≤ b → V σ ⊆ V σ')
    (hVlow : ∀ σ, a ≤ σ → σ ≤ b → c0 ≤ ρ.real (V σ))
    {w : X → ℝ} (hw : Measurable w) (hpos : ∀ x, 0 < w x) (hint : IntegrableOn w (V b) ρ)
    (hsup : ∀ σ σ', a ≤ σ → σ < σ' → σ' ≤ b → ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ᵐ x ∂ρ, x ∈ V σ →
        w x ≤ (Cs * (σ' - σ) ^ (-γ)) ^ (1 / α) * (⨍ y in V σ', w y ^ α ∂ρ) ^ (1 / α))
    (s : ℝ) (htail : ∀ lam : ℝ, 0 < lam →
      ρ (V b ∩ {x | lam < Real.log (w x) + s}) ≤ ENNReal.ofReal (Cl / lam)) :
    ∫ x in V a, w x ∂ρ ≤ Real.exp (-s) * bgBound a b γ Cs c0 Cl := by
  set c := bgConst a b γ Cs c0 Cl with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  have hba : 0 < b - a := sub_pos.mpr hab
  let p : ℝ → ℝ := fun τ => a + 2 * (b - a) * (τ - 1 / 2)
  have hp_ge : ∀ τ, 1 / 2 ≤ τ → a ≤ p τ := fun τ h => by
    simp only [p]; nlinarith
  have hp_le : ∀ τ, τ ≤ 1 → p τ ≤ b := fun τ h => by
    simp only [p]; nlinarith
  have hp_lt : ∀ τ τ', τ < τ' → p τ < p τ' := fun τ τ' h => by
    simp only [p]; nlinarith
  have hp1 : p 1 = b := by simp only [p]; ring
  have hp2 : p (1 / 2) = a := by simp only [p]; ring
  have hexp : 0 < Real.exp s := Real.exp_pos s
  let f : X → ℝ := fun x => Real.exp s * w x
  have hfm : Measurable f := hw.const_mul _
  have hfpos : ∀ x, 0 < f x := fun x => mul_pos hexp (hpos x)
  have hfint : IntegrableOn f (V b) ρ := hint.const_mul _
  have hER := PDE.Bombieri.bombieri_giusti (X := X) (1 / 2) 1 c γ (by norm_num) (by norm_num)
    one_pos hc1 hγ ρ (fun τ => V (p τ))
    (fun σ h1 h2 => hVm _ (hp_ge σ h1) (hp_le σ h2))
    (fun σ' σ h1 h2 h3 => by
      rcases h2.eq_or_lt with h | h
      · rw [h]
      · exact hVmono _ _ (hp_ge σ' h1) (hp_lt _ _ h).le (hp_le σ h3))
    f hfm hfpos (by
      rw [show p 1 = b from hp1, ENNReal.ofReal_one]
      exact (memLp_one_iff_integrable.mpr hfint).eLpNorm_lt_top)
    (fun lam hlam => by
      rw [hp1]
      have hClc : Cl ≤ c := (le_max_left _ _).trans (le_max_right _ _)
      refine (measure_mono ?_).trans ((htail lam hlam).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hClc hlam.le)))
      intro x ⟨hx1, hx2⟩
      refine ⟨hx1, ?_⟩
      simp only [Set.mem_ofPred_eq, f] at hx2 ⊢
      rw [Real.log_mul hexp.ne' (hpos x).ne', Real.log_exp] at hx2
      linarith)
    (fun σ' σ h1 h2 h3 α hα hαle => by
      have hα12 : α ≤ 1 / 2 := hαle.trans (by norm_num)
      have hα1 : α ≤ 1 := by linarith
      have hlt := hp_lt σ' σ h2
      have hsub : V (p σ) ⊆ V b := hVmono _ _ (hp_ge σ (by linarith)) (hp_le σ h3) le_rfl
      have hK : 0 < Cs * (p σ - p σ') ^ (-γ) :=
        mul_pos hCs (Real.rpow_pos_of_pos (sub_pos.mpr hlt) _)
      have key := rh_step ρ (hVm _ (hp_ge σ' h1) (hp_le σ' (by linarith))) 
        (hVmono _ _ (hp_ge σ' h1) hlt.le (hp_le σ h3)) hw hpos (hint.mono_set hsub) hK hc0
        (hVlow _ (hp_ge σ (by linarith)) (hp_le σ h3)) hα hα1
        (hsup (p σ') (p σ) (hp_ge σ' h1) hlt (hp_le σ h3) α hα hα12)
      have hscale : ∀ (q : ℝ≥0∞) (μ : Measure X),
          eLpNorm f q μ = ENNReal.ofReal (Real.exp s) * eLpNorm w q μ := by
        intro q μ
        have := eLpNorm_const_smul (Real.exp s) w q μ
        rw [Real.enorm_eq_ofReal hexp.le] at this
        exact this
      have hmon : (Cs * (p σ - p σ') ^ (-γ) / c0) ^ (1 / α - 1) ≤
          (c * (σ - σ') ^ (-γ)) ^ (1 / α - 1 / 1) := by
        have hσ : 0 < σ - σ' := sub_pos.mpr h2
        have hdiff : p σ - p σ' = 2 * (b - a) * (σ - σ') := by simp only [p]; ring
        have hcc : Cs / c0 * (2 * (b - a)) ^ (-γ) ≤ c := (le_max_right _ _).trans' (le_max_right _ _)
        have hexpo : 0 ≤ 1 / α - 1 := by
          rw [sub_nonneg, le_div_iff₀ hα]; linarith
        rw [div_one]
        refine Real.rpow_le_rpow (by positivity) ?_ hexpo
        rw [hdiff, Real.mul_rpow (by positivity) hσ.le]
        calc _ = (Cs / c0 * (2 * (b - a)) ^ (-γ)) * (σ - σ') ^ (-γ) := by
              rw [div_eq_mul_inv]; ring
          _ ≤ _ := by gcongr
      rw [ENNReal.ofReal_one, hscale, hscale]
      calc ENNReal.ofReal (Real.exp s) * eLpNorm w 1 (ρ.restrict (V (p σ')))
          ≤ ENNReal.ofReal (Real.exp s) * (ENNReal.ofReal ((Cs * (p σ - p σ') ^ (-γ) / c0) ^
              (1 / α - 1)) * eLpNorm w (ENNReal.ofReal α) (ρ.restrict (V (p σ)))) := by gcongr
        _ ≤ ENNReal.ofReal (Real.exp s) * (ENNReal.ofReal ((c * (σ - σ') ^ (-γ)) ^
              (1 / α - 1 / 1)) * eLpNorm w (ENNReal.ofReal α) (ρ.restrict (V (p σ)))) := by
            gcongr
        _ = _ := by ring)
  have hsubA : V a ⊆ V b := hVmono _ _ le_rfl hab.le le_rfl
  have hfA : IntegrableOn f (V a) ρ := hfint.mono_set hsubA
  rw [hp2, ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm hfm.aestronglyMeasurable] at hER
  have hconv : ∫⁻ x in V a, ‖f x‖ₑ ∂ρ = ENNReal.ofReal (∫ x in V a, f x ∂ρ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfA (Filter.Eventually.of_forall fun x => (hfpos x).le)]
    exact lintegral_congr fun x => Real.enorm_eq_ofReal (hfpos x).le
  rw [hconv, ENNReal.ofReal_le_ofReal_iff (PDE.Bombieri.giustiConst_pos _ _ _ _).le] at hER
  have hmul : ∫ x in V a, f x ∂ρ = Real.exp s * ∫ x in V a, w x ∂ρ := integral_const_mul _ _
  rw [hmul] at hER
  have : Real.exp (-s) * (Real.exp s * ∫ x in V a, w x ∂ρ) ≤ Real.exp (-s) * _ :=
    mul_le_mul_of_nonneg_left hER (Real.exp_pos _).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
  exact this

end IsotropicDrift.Foundations.HarnackTools
