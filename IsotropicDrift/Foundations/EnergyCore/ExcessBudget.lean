/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.EnergyCore.Shift
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Analysis.Complex.Exponential

/-!
# Final excess comparisons at the two cube sizes

The matrix estimates at the end of Section 12. The comparison
starts once the quadratic-form perturbation has been paid for.
-/

public section

open Matrix
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.EnergyCore

variable {d : ℕ}

private theorem epsShifted_nonneg (p : ConstructionParams d) (i : ℕ) :
    0 ≤ p.epsShifted i := by
  unfold ConstructionParams.epsShifted ConstructionParams.rShifted
  positivity

private theorem epsShifted_le (p : ConstructionParams d) (i : ℕ) :
    p.epsShifted i ≤ 1 / 10 ^ 4 := by
  have ht := p.K.tau_pos p.S.one_lt_alpha
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (neg_nonpos.mpr ht.le)

private theorem eps_eq_epsShifted (p : ConstructionParams d) (n : ℕ) :
    p.S.eps n = p.epsShifted (n + 2) := rfl

private theorem epsShifted_antitone (p : ConstructionParams d) : Antitone p.epsShifted := by
  intro i j hij
  have ht := p.K.tau_pos p.S.one_lt_alpha
  have hm := (Scales.exponent_strictMono ht (show 0 < p.S.mBase from p.S.one_le_mBase)).monotone hij
  have hr : p.rShifted i ≤ p.rShifted j := by
    unfold ConstructionParams.rShifted
    rw [mShifted_eq_exponent, mShifted_eq_exponent]
    exact pow_le_pow_right₀ (by norm_num) hm
  have hi : 0 < p.rShifted i := by unfold ConstructionParams.rShifted; positivity
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hi hr (neg_nonpos.mpr ht.le)) (by norm_num)

private theorem epsLadder_payment (p : ConstructionParams d) (n k : ℕ)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) :
    p.epsLadder n (k - 1) + 5 * p.S.eps n ≤ p.epsLadder (n + 1) k := by
  rw [eps_eq_epsShifted]
  have h := epsShifted_nonneg p (n + 2)
  interval_cases k
  · simp only [Nat.reduceSub, ConstructionParams.epsLadder, ConstructionParams.epsFactor,
      one_mul, Nat.sub_zero, show n + 1 + 2 - 1 = n + 2 by omega]
    linarith only [h]
  · simp only [Nat.reduceSub, ConstructionParams.epsLadder, ConstructionParams.epsFactor,
      show n + 2 - 1 = n + 1 by omega, show n + 1 + 2 - 2 = n + 1 by omega]
    have hle := epsShifted_antitone p (Nat.le_succ (n + 1))
    linarith only [hle, h]

private theorem exp_mul_payment {e t : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 7 / 10000)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 10000) :
    Real.exp (4 * t) * (1 + e + t / 2) ≤ 1 + e + 5 * t := by
  have hexp := Real.exp_bound_div_one_sub_of_interval
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ht₀) (by linarith only [ht])
  have hnonneg : 0 ≤ t * (1 / 2 - 4 * e - 20 * t) :=
    mul_nonneg ht₀ (by linarith only [he, ht])
  calc
    _ ≤ (1 / (1 - 4 * t)) * (1 + e + t / 2) :=
      mul_le_mul_of_nonneg_right hexp (by linarith only [he₀, ht₀])
    _ = (1 + e + t / 2) / (1 - 4 * t) := by rw [div_mul_eq_mul_div, one_mul]
    _ ≤ _ := (div_le_iff₀ (by linarith only [ht])).2 (by linarith only [hnonneg])

/-- The last comparison of Section 12, with the old excess measured at `σ_{n+1}`. -/
theorem matrixExcess_next_side {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (n : ℕ) {Xplus Xminus : Mat2 d}
    (hplus : Matrix.PosDef Xplus) (hminus : Matrix.PosDef Xminus)
    {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 ≤ κ) (hκmax : κ ≤ S.eps (n + 1) / 2)
    (hold : matrixExcess Xminus σ ≤ S.eps (n + 1) / 8)
    (h : ∀ p q : PDE.Vec d,
      |vec2 p q ⬝ᵥ ((Xplus - Xminus) *ᵥ vec2 p q)| ≤ κ * loadEnergy σ p q) :
    matrixExcess Xplus σ ≤ S.eps (n + 1) := by
  have hpert := matrixExcess_le_add_of_quadratic_perturbation hplus hminus hσ hκ h
  have hn : 0 ≤ S.eps (n + 1) := by unfold ScaleParameters.eps ScaleParameters.r; positivity
  linarith only [hpert, hκmax, hold, hn]

/-- The last comparison of Section 12, for `j = n + 1 - k` with `k ∈ {1,2}`. -/
theorem matrixExcess_previous_side (p : ConstructionParams d) (n k : ℕ)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) {Xplus Xminus : Mat2 d}
    (hplus : Matrix.PosDef Xplus) (hminus : Matrix.PosDef Xminus)
    {σ σ' κ : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (hκ : 0 ≤ κ)
    (hκmax : κ ≤ p.S.eps n / 2) (hσshift : |Real.log (σ' / σ)| ≤ 4 * p.S.eps n)
    (hold : matrixExcess Xminus σ ≤ p.epsLadder n (k - 1))
    (h : ∀ u v : PDE.Vec d,
      |vec2 u v ⬝ᵥ ((Xplus - Xminus) *ᵥ vec2 u v)| ≤ κ * loadEnergy σ u v) :
    matrixExcess Xplus σ' ≤ p.epsLadder (n + 1) k := by
  have hpert := matrixExcess_le_add_of_quadratic_perturbation hplus hminus hσ hκ h
  have hshift := one_add_matrixExcess_le_shift hplus hσ hσ'
  have ht₀ : 0 ≤ p.S.eps n := eps_eq_epsShifted p n ▸ epsShifted_nonneg p (n + 2)
  have ht : p.S.eps n ≤ 1 / 10000 := by
    rw [eps_eq_epsShifted]
    simpa only [show (10 : ℝ) ^ (4 : ℕ) = 10000 by norm_num] using epsShifted_le p (n + 2)
  have hfactor : 0 ≤ ConstructionParams.epsFactor (k - 1) ∧
      ConstructionParams.epsFactor (k - 1) ≤ 7 := by
    interval_cases k <;> norm_num [ConstructionParams.epsFactor]
  have he₀ : 0 ≤ p.epsLadder n (k - 1) := mul_nonneg hfactor.1 (epsShifted_nonneg p _)
  have he : p.epsLadder n (k - 1) ≤ 7 / 10000 := by
    change ConstructionParams.epsFactor (k - 1) * p.epsShifted (n + 2 - (k - 1)) ≤ _
    exact (mul_le_mul hfactor.2 (epsShifted_le p _) (epsShifted_nonneg p _) (by norm_num)).trans_eq (by ring)
  have hbound : 1 + matrixExcess Xplus σ ≤
      1 + p.epsLadder n (k - 1) + p.S.eps n / 2 := by
    linarith only [hpert, hold, hκmax]
  have htarget := calc
    1 + matrixExcess Xplus σ'
      ≤ Real.exp |Real.log (σ' / σ)| * (1 + matrixExcess Xplus σ) := hshift
    _ ≤ Real.exp (4 * p.S.eps n) * (1 + p.epsLadder n (k - 1) + p.S.eps n / 2) :=
      mul_le_mul (Real.exp_le_exp.mpr hσshift) hbound
        (add_nonneg zero_le_one (le_max_right _ _)) (Real.exp_nonneg _)
    _ ≤ 1 + p.epsLadder n (k - 1) + 5 * p.S.eps n := exp_mul_payment he₀ he ht₀ ht
    _ ≤ 1 + p.epsLadder (n + 1) k := by
      simpa only [add_assoc] using add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) (epsLadder_payment p n k hk₁ hk₂)
  exact le_of_add_le_add_left htarget

end IsotropicDrift.Foundations.EnergyCore

end
