/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackTools.Constants
public import Mathlib.MeasureTheory.Integral.Average
import IsotropicDrift.Foundations.HarnackTools.MoserPower
import IsotropicDrift.Foundations.HarnackTools.RecCoefficient
import IsotropicDrift.Foundations.HarnackTools.Step4Exponents

/-!
# From the power recurrence to the mean bound

The choice of exponents, drift bounds and iteration of Section 9.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

private theorem exponentGap_lt_one {κ : ℝ} (hκ : 1 < κ) : exponentGap κ < 1 := by
  have hpos := Real.rpow_pos_of_pos (zero_lt_one.trans hκ) (-(1 / 4 : ℝ))
  exact (min_le_left _ _).trans_lt (sub_lt_self _ hpos)

private theorem exists_moser_exponents {κ Θ α : ℝ} (hκ : 1 < κ) (hκ₂ : κ ≤ 2)
    (hΘ : 1 ≤ Θ) (hα : 0 < α) (hα₁ : α ≤ 1) (neg : Bool) :
    ∃ α' : ℝ, 0 < α' ∧ α' ≤ α ∧ α ≤ 2 * α' ∧
      ∀ j : ℕ, let t := (if neg then -Θ⁻¹ else Θ⁻¹) * α' * κ ^ j
        t ≠ 0 ∧ t ≠ 1 ∧ |t| * Θ ≤ κ ^ j ∧ exponentGap κ ≤ |t - 1| := by
  have hΘ₀ : 0 < Θ := zero_lt_one.trans_le hΘ
  have hκ₀ : 0 < κ := zero_lt_one.trans hκ
  have bound (α' : ℝ) (ha : 0 ≤ α') (hb : α' ≤ α) (j : ℕ) :
      |(if neg then -Θ⁻¹ else Θ⁻¹) * α' * κ ^ j| * Θ ≤ κ ^ j := by
    have hsign : |if neg then -Θ⁻¹ else Θ⁻¹| = Θ⁻¹ := by
      cases neg <;> simp [abs_of_pos (inv_pos.mpr hΘ₀)]
    rw [abs_mul, abs_mul, hsign, abs_of_nonneg ha, abs_of_nonneg (pow_nonneg hκ₀.le _)]
    have he : Θ⁻¹ * α' * κ ^ j * Θ = α' * κ ^ j := by field_simp
    rw [he]
    exact mul_le_of_le_one_left (pow_nonneg hκ₀.le _) (hb.trans hα₁)
  cases neg
  · obtain ⟨α', hchoice, havoid⟩ := exists_exponent_witness hκ hΘ₀ hα
    have hpow₀ := Real.rpow_pos_of_pos hκ₀ (-(1 / 2 : ℝ))
    have hpow₁ : κ ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [← Real.rpow_zero κ]
      exact Real.rpow_le_rpow_of_exponent_le hκ.le (by norm_num)
    have hpow₂ : (1 / 2 : ℝ) ≤ κ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hκ₀.le]
      have hb : κ ^ (1 / 2 : ℝ) ≤ κ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hκ.le (by norm_num)
      rw [Real.rpow_one] at hb
      simpa only [one_div] using
        inv_anti₀ (Real.rpow_pos_of_pos hκ₀ (1 / 2 : ℝ)) (hb.trans hκ₂)
    have ha : 0 < α' := by rcases hchoice with rfl | rfl
                           · exact hα
                           · exact mul_pos hα hpow₀
    have hb : α' ≤ α := by rcases hchoice with rfl | rfl
                           · exact le_rfl
                           · exact mul_le_of_le_one_right hα.le hpow₁
    have hc : α ≤ 2 * α' := by
      rcases hchoice with rfl | rfl
      · linarith only [hα]
      · have := mul_le_mul_of_nonneg_left hpow₂ hα.le
        linarith only [this]
    refine ⟨α', ha, hb, hc, fun j => ?_⟩
    have he : Θ⁻¹ * α' * κ ^ j = α' * κ ^ j / Θ := by rw [div_eq_inv_mul, mul_assoc]
    have hg := exponentGap_le_abs_sub_one (havoid j)
    rw [← he] at hg
    refine ⟨(mul_pos (mul_pos (inv_pos.mpr hΘ₀) ha) (pow_pos hκ₀ _)).ne', ?_,
      bound α' ha.le hb j, hg⟩
    intro ht
    change Θ⁻¹ * α' * κ ^ j = 1 at ht
    rw [ht, sub_self, abs_zero] at hg
    exact (exponentGap_pos hκ).not_ge hg
  · refine ⟨α, hα, le_rfl, by linarith only [hα], fun j => ?_⟩
    have ht : -Θ⁻¹ * α * κ ^ j < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hΘ₀)) hα)
        (pow_pos hκ₀ _)
    have hgap : exponentGap κ ≤ |-Θ⁻¹ * α * κ ^ j - 1| := by
      refine (exponentGap_lt_one hκ).le.trans ?_
      rw [abs_of_nonpos (by linarith only [ht])]
      linarith only [ht]
    exact ⟨ht.ne, (ht.trans zero_lt_one).ne, bound α hα.le le_rfl j, hgap⟩

/-- Step 4, Section 9. A power recurrence gives the mean bound
for both signs, with constants uniform in the drift budgets. -/
theorem moser_of_power_recurrence {κ C₀ M : ℝ} (hκ : 1 < κ) (hκ₂ : κ ≤ 2) (hC₀ : 1 ≤ C₀) :
    ∃ Cs ν : ℝ, 0 < Cs ∧ 0 < ν ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) (V : ℝ → Set X) (h : X → ℝ)
        (ηE ηI : ℝ), 0 ≤ ηE → 0 ≤ ηI →
        let Θ := 1 + ηE + ηI
        Measurable h → (∀ x, 0 < h x) →
        (∀ σ σ', 1 / 2 ≤ σ → σ ≤ σ' → σ' ≤ 2 / 3 → V σ ⊆ V σ') →
        (∀ σ σ' t : ℝ, 1 / 2 ≤ σ → σ < σ' → σ' ≤ 2 / 3 → t ≠ 0 → t ≠ 1 →
          (∫⁻ x in V σ, ENNReal.ofReal (h x ^ (κ * t)) ∂μ) ^ (1 / κ) ≤
            ENNReal.ofReal (C₀ * ((1 + harnackBigM t) / (σ' - σ) ^ 2 +
              (harnackBigM t * ηE ^ 2) ^ 3 + (harnackBigM t * ηI ^ 2) ^ 2)) *
              ∫⁻ x in V σ', ENNReal.ofReal (h x ^ t) ∂μ) →
        ∀ (neg : Bool) (σ σ' α : ℝ), 1 / 2 ≤ σ → σ < σ' → σ' ≤ 2 / 3 → 0 < α → α ≤ 1 →
          μ (V σ') ≠ ⊤ → μ.real (V σ') ≤ M →
          let s := if neg then -Θ⁻¹ else Θ⁻¹
          IntegrableOn (fun x => h x ^ (s * α)) (V σ') μ →
          ∀ᵐ x ∂μ, x ∈ V σ → h x ^ s ≤
            (Cs * (σ' - σ) ^ (-ν)) ^ (1 / α) *
              (⨍ y in V σ', h y ^ (s * α) ∂μ) ^ (1 / α) := by
  let c := exponentGap κ
  let K := 40 * C₀ * (6 * (1 + c⁻¹ ^ 2)) ^ 3 * κ ^ 12
  have hκ₀ : 0 < κ := zero_lt_one.trans hκ
  have hd : 0 < κ - 1 := sub_pos.mpr hκ
  have hc : 0 < c := exponentGap_pos hκ
  have hK : 1 ≤ K := by
    have hbase : (1 : ℝ) ≤ 6 * (1 + c⁻¹ ^ 2) := by linarith only [sq_nonneg c⁻¹]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hC₀)
        (one_le_pow₀ hbase)) (one_le_pow₀ hκ.le)
  refine ⟨(max 1 ((2 ^ (2 : ℝ) * K) ^ (κ ^ 2 / (κ - 1) ^ 2) * M)) ^ 2,
    2 * (2 * κ / (κ - 1)), pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _,
    mul_pos (by norm_num) (div_pos (mul_pos (by norm_num) hκ₀) hd), ?_⟩
  intro X _ μ V h ηE ηI hE hI Θ hh hh₀ hmono hrec neg σ σ' α hσ hgap hσ' hα hα₁ hfin hM s hint
  have hΘ : 1 ≤ Θ := by dsimp only [Θ]; linarith only [hE, hI]
  have hEΘ : ηE ≤ Θ := by dsimp only [Θ]; linarith only [hI]
  have hIΘ : ηI ≤ Θ := by dsimp only [Θ]; linarith only [hE]
  obtain ⟨α', hα'₀, hα'α, hαα', hexp⟩ := exists_moser_exponents hκ hκ₂ hΘ hα hα₁ neg
  apply moser_sup_pow μ V hκ (by norm_num : (0 : ℝ) < 2) hK hα'₀ hα'α hαα' hmono hh hh₀ ?_
    hσ hgap hσ' (by linarith only [hσ, hσ']) hfin hM hint
  intro j r r' hr hrr' hr'
  let t := s * α' * κ ^ j
  obtain ⟨ht₀, ht₁, ht, hct⟩ := hexp j
  have hΔ : 0 < r' - r := sub_pos.mpr hrr'
  have hΔ₁ : r' - r ≤ 1 := by linarith only [hr, hr']
  have hsmall : 0 < (1 / 2 : ℝ) ^ (j + 1) * (r' - r) := by positivity
  have hsmall' : (1 / 2 : ℝ) ^ (j + 1) * (r' - r) ≤ r' - r :=
    mul_le_of_le_one_left hΔ.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hm : 0 ≤ 1 + harnackBigM t := by unfold harnackBigM; positivity
  have hcoef :
      C₀ * ((1 + harnackBigM t) / (r' - r) ^ 2 + (harnackBigM t * ηE ^ 2) ^ 3 +
        (harnackBigM t * ηI ^ 2) ^ 2) ≤ K ^ (1 + j) * (r' - r) ^ (-(2 : ℝ)) := by
    refine le_trans ?_ (harnack_rec_bracket_le hc hκ.le hΘ hE hI hEΘ hIΘ
      ht hct hC₀ hΔ hΔ₁)
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (div_le_div_of_nonneg_left hm (pow_pos hsmall _) (pow_le_pow_left₀ hsmall.le hsmall' _))
        le_rfl) le_rfl) (zero_le_one.trans hC₀)
  refine (hrec r r' t hr hrr' hr' ht₀ ht₁).trans ?_
  gcongr

end IsotropicDrift.Foundations.HarnackCore

end
