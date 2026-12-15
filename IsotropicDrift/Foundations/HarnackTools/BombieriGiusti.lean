/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IsotropicDrift.Foundations.HarnackTools.BGCore
import IsotropicDrift.Foundations.HarnackTools.BGNormalize

/-! # The Bombieri–Giusti lemma in the form used at Section 9

On a finite measure space with nested measurable sets `V σ` (`a ≤ σ ≤ b`) of measure between
`c₁` and `c₂`, a positive integrable `u` with integrable `u⁻¹` satisfying the sup bounds
`ess sup_{V σ} f ≤ [Cs (σ'-σ)^{-γ}]^{1/α} (⨍_{V σ'} f^α dμ)^{1/α}` for `f ∈ {u, u⁻¹}` and
`0 < α ≤ 1/2`, and the logarithmic condition `⨍_{V b} |log u - m| dμ ≤ Cl`, satisfies
`⨍_{V a} u · ⨍_{V a} u⁻¹ ≤ C`, with `C` depending only on `a, b, γ, Cs, c₁, c₂, Cl`.

The proof normalises `μ` to a probability measure and applies EllipticRegularityLean's `PDE.Bombieri.bombieri_giusti` to
`e^{-m} u` and `e^{m} u⁻¹`; the logarithmic condition gives their one-sided weak-`L¹` tails by
Markov's inequality.
-/

public section

universe u₀

namespace IsotropicDrift.Foundations.HarnackTools

open MeasureTheory
open scoped ENNReal

section Tail

variable {X : Type*} [MeasurableSpace X]

private theorem tail_bound (ρ : Measure X) [IsFiniteMeasure ρ] (S : Set X) {g h : X → ℝ}
    (hg : IntegrableOn g S ρ) (hg0 : ∀ x, 0 ≤ g x) (hgh : ∀ x, h x ≤ g x) {Cl : ℝ}
    (hint : ∫ x in S, g x ∂ρ ≤ Cl) {lam : ℝ} (hlam : 0 < lam) :
    ρ (S ∩ {x | lam < h x}) ≤ ENNReal.ofReal (Cl / lam) := by
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := ρ.restrict S)
    (Filter.Eventually.of_forall hg0) hg lam
  have hreal : (ρ.restrict S).real {x | lam ≤ g x} ≤ Cl / lam := by
    rw [le_div_iff₀ hlam, mul_comm]
    linarith [hmk, hint]
  calc ρ (S ∩ {x | lam < h x}) ≤ ρ ({x | lam < h x} ∩ S) := by rw [Set.inter_comm]
    _ ≤ (ρ.restrict S) {x | lam < h x} := Measure.le_restrict_apply _ _
    _ ≤ (ρ.restrict S) {x | lam ≤ g x} :=
        measure_mono fun x hx => show lam ≤ g x from (le_of_lt (show lam < h x from hx)).trans (hgh x)
    _ = ENNReal.ofReal ((ρ.restrict S).real {x | lam ≤ g x}) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end Tail

private theorem abs_log_le {x : ℝ} (hx : 0 < x) : |Real.log x| ≤ x + x⁻¹ := by
  rw [abs_le]
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h2
  have := inv_pos.mpr hx
  constructor <;> linarith

/-- **Bombieri–Giusti lemma** in the form used at Section 9 (BG, Theorem 4),
on a measure space with nested measurable sets `V σ`, `a ≤ σ ≤ b`. The constant `C` depends only
on `a, b, γ, Cs, c₁, c₂, Cl`. -/
theorem bombieri_giusti_paper {a b : ℝ} (hab : a < b) {γ Cs c₁ c₂ Cl : ℝ} (hγ : 0 < γ)
    (hCs : 0 < Cs) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u₀} [MeasurableSpace X] (μ : Measure X) (V : ℝ → Set X)
      (u : X → ℝ) (m : ℝ),
      (∀ σ, a ≤ σ → σ ≤ b → MeasurableSet (V σ)) →
      (∀ σ σ', a ≤ σ → σ ≤ σ' → σ' ≤ b → V σ ⊆ V σ') →
      (∀ σ, a ≤ σ → σ ≤ b → c₁ ≤ μ.real (V σ) ∧ μ.real (V σ) ≤ c₂) →
      Measurable u → (∀ x, 0 < u x) →
      IntegrableOn u (V b) μ → IntegrableOn (fun x => (u x)⁻¹) (V b) μ →
      (∀ σ σ', a ≤ σ → σ < σ' → σ' ≤ b → ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
        (∀ᵐ x ∂μ, x ∈ V σ → u x ≤
          (Cs * (σ' - σ) ^ (-γ)) ^ (1 / α) * (⨍ y in V σ', u y ^ α ∂μ) ^ (1 / α)) ∧
        (∀ᵐ x ∂μ, x ∈ V σ → (u x)⁻¹ ≤
          (Cs * (σ' - σ) ^ (-γ)) ^ (1 / α) * (⨍ y in V σ', (u y)⁻¹ ^ α ∂μ) ^ (1 / α))) →
      ⨍ x in V b, |Real.log (u x) - m| ∂μ ≤ Cl →
      (⨍ x in V a, u x ∂μ) * (⨍ x in V a, (u x)⁻¹ ∂μ) ≤ C := by
  set c₂' := max c₂ c₁ with hc₂'
  have hc₂'pos : 0 < c₂' := lt_max_of_lt_right hc₁
  set c0 := c₁ / c₂' with hc0
  have hc0pos : 0 < c0 := div_pos hc₁ hc₂'pos
  set G := bgBound a b γ Cs c0 Cl with hG
  have hGpos : 0 < G := PDE.Bombieri.giustiConst_pos _ _ _ _
  refine ⟨c0⁻¹ ^ 2 * G ^ 2, by positivity, ?_⟩
  intro X _ μ V u m hVm hVmono hVmeas hu hupos hint hinv hsup hlog
  have hbb : a ≤ b := hab.le
  obtain ⟨hbl, hbh⟩ := hVmeas b hbb le_rfl
  have hb0 : μ (V b) ≠ 0 := fun h => by
    simp [measureReal_def, h] at hbl; linarith
  have hbtop : μ (V b) ≠ ⊤ := fun h => by
    simp [measureReal_def, h] at hbl; linarith
  set ρ := normalizeOn μ (V b) with hρ
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_normalizeOn hb0 hbtop
  have hρμ : ρ ≪ μ := (Measure.smul_absolutelyContinuous).trans
    Measure.restrict_le_self.absolutelyContinuous
  have hsubb : ∀ σ, a ≤ σ → σ ≤ b → V σ ⊆ V b := fun σ h1 h2 => hVmono σ b h1 h2 le_rfl
  have hlow : ∀ σ, a ≤ σ → σ ≤ b → c0 ≤ ρ.real (V σ) := by
    intro σ h1 h2
    rw [measureReal_def, normalizeOn_apply (hsubb σ h1 h2), ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    have hσ := hVmeas σ h1 h2
    have hbr : μ.real (V b) ≤ c₂' := hbh.trans (le_max_left _ _)
    have hbpos : 0 < μ.real (V b) := hc₁.trans_le hbl
    rw [hc0, div_le_iff₀ hc₂'pos, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hbpos]
    nlinarith [hσ.1, hbr]
  have hmean : ∀ (f : X → ℝ) σ, a ≤ σ → σ ≤ b →
      ⨍ y in V σ, f y ∂ρ = ⨍ y in V σ, f y ∂μ := fun f σ h1 h2 =>
    setAverage_normalizeOn (hsubb σ h1 h2) hb0 hbtop f
  have hintρ : ∀ {w : X → ℝ}, IntegrableOn w (V b) μ → IntegrableOn w (V b) ρ := by
    intro w hw
    unfold IntegrableOn at hw ⊢
    rw [hρ, restrict_normalizeOn subset_rfl]
    exact hw.smul_measure (ENNReal.inv_ne_top.mpr hb0)
  have hinvm : Measurable (fun x => (u x)⁻¹) := hu.inv
  have hinvpos : ∀ x, 0 < (u x)⁻¹ := fun x => inv_pos.mpr (hupos x)
  -- the logarithmic tails
  have hgint : IntegrableOn (fun x => |Real.log (u x) - m|) (V b) ρ := by
    have hdom : IntegrableOn (fun x => u x + (u x)⁻¹ + |m|) (V b) ρ :=
      ((hintρ hint).add (hintρ hinv)).add (integrableOn_const (measure_ne_top _ _))
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (continuous_abs.measurable.comp
        ((Real.measurable_log.comp hu).sub_const m)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      calc |Real.log (u x) - m| ≤ |Real.log (u x)| + |m| := abs_sub _ _
        _ ≤ _ := by linarith [abs_log_le (hupos x)]
  have hgl : ∫ x in V b, |Real.log (u x) - m| ∂ρ ≤ Cl := by
    rw [hρ, setIntegral_normalizeOn subset_rfl]
    rw [setAverage_eq, smul_eq_mul] at hlog
    exact hlog
  have htail : ∀ (w : X → ℝ) (s : ℝ), (∀ x, w x = u x ∨ w x = (u x)⁻¹) →
      (∀ x, Real.log (w x) + s ≤ |Real.log (u x) - m|) → ∀ lam : ℝ, 0 < lam →
      ρ (V b ∩ {x | lam < Real.log (w x) + s}) ≤ ENNReal.ofReal (Cl / lam) := by
    intro w s _ hle lam hlam
    exact tail_bound ρ (V b) hgint (fun x => abs_nonneg _) hle hgl hlam
  have hsupρ : ∀ (w : X → ℝ), (∀ σ σ', a ≤ σ → σ < σ' → σ' ≤ b → ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ᵐ x ∂μ, x ∈ V σ → w x ≤
        (Cs * (σ' - σ) ^ (-γ)) ^ (1 / α) * (⨍ y in V σ', w y ^ α ∂μ) ^ (1 / α)) →
      ∀ σ σ', a ≤ σ → σ < σ' → σ' ≤ b → ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ᵐ x ∂ρ, x ∈ V σ → w x ≤
        (Cs * (σ' - σ) ^ (-γ)) ^ (1 / α) * (⨍ y in V σ', w y ^ α ∂ρ) ^ (1 / α) := by
    intro w hw σ σ' h1 h2 h3 α hα hα2
    rw [hmean _ σ' (by linarith) h3]
    exact hρμ.ae_le (hw σ σ' h1 h2 h3 α hα hα2)
  have h1 := bg_core ρ V hab hγ hCs hc0pos hVm hVmono hlow hu hupos (hintρ hint)
    (hsupρ u fun σ σ' h1 h2 h3 α hα hα2 => (hsup σ σ' h1 h2 h3 α hα hα2).1) (-m)
    (htail u (-m) (fun x => Or.inl rfl) fun x => by
      rw [← sub_eq_add_neg]; exact le_abs_self _)
  have h2 := bg_core ρ V hab hγ hCs hc0pos hVm hVmono hlow hinvm hinvpos (hintρ hinv)
    (hsupρ _ fun σ σ' h1 h2 h3 α hα hα2 => (hsup σ σ' h1 h2 h3 α hα hα2).2) m
    (htail _ m (fun x => Or.inr rfl) fun x => by
      rw [Real.log_inv, abs_sub_comm]; refine le_trans (le_of_eq (by ring)) (le_abs_self _))
  have hconv : ∀ (w : X → ℝ), (⨍ x in V a, w x ∂μ) = (ρ.real (V a))⁻¹ * ∫ x in V a, w x ∂ρ := by
    intro w
    rw [← hmean w a le_rfl hab.le, setAverage_eq, smul_eq_mul]
  have hρa : c0 ≤ ρ.real (V a) := hlow a le_rfl hab.le
  have hI1 : 0 ≤ ∫ x in V a, u x ∂ρ := integral_nonneg fun x => (hupos x).le
  have hI2 : 0 ≤ ∫ x in V a, (u x)⁻¹ ∂ρ := integral_nonneg fun x => (hinvpos x).le
  have hm1 : (ρ.real (V a))⁻¹ ≤ c0⁻¹ := inv_anti₀ hc0pos hρa
  have h1' : ∫ x in V a, u x ∂ρ ≤ Real.exp m * G := by simpa only [neg_neg] using h1
  have h2' : ∫ x in V a, (u x)⁻¹ ∂ρ ≤ Real.exp (-m) * G := h2
  rw [hconv, hconv]
  calc (ρ.real (V a))⁻¹ * (∫ x in V a, u x ∂ρ) * ((ρ.real (V a))⁻¹ * ∫ x in V a, (u x)⁻¹ ∂ρ)
      = (ρ.real (V a))⁻¹ * (ρ.real (V a))⁻¹ *
        ((∫ x in V a, u x ∂ρ) * ∫ x in V a, (u x)⁻¹ ∂ρ) := by ring
    _ ≤ c0⁻¹ * c0⁻¹ * ((Real.exp m * G) * (Real.exp (-m) * G)) := by
        gcongr
    _ = c0⁻¹ ^ 2 * G ^ 2 := by
        have : Real.exp m * Real.exp (-m) = 1 := by rw [← Real.exp_add]; simp
        calc _ = c0⁻¹ ^ 2 * G ^ 2 * (Real.exp m * Real.exp (-m)) := by ring
          _ = _ := by rw [this, mul_one]

end IsotropicDrift.Foundations.HarnackTools
