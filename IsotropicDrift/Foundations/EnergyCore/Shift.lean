/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Perturbation of the excess and its reference scalar

The two estimates of `e.en.shift` in Section 12 of the paper.
-/

public section

open Matrix
open IsotropicDrift.Construction (loadEnergy)

namespace IsotropicDrift.Foundations.EnergyCore

variable {d : ℕ}

private theorem quadratic_sub (X Y : Mat2 d) (P : Vec2 d) :
    P ⬝ᵥ ((X - Y) *ᵥ P) = P ⬝ᵥ (X *ᵥ P) - P ⬝ᵥ (Y *ᵥ P) := by
  rw [sub_mulVec, dotProduct_sub]

private theorem quadratic_smul (c : ℝ) (X : Mat2 d) (P : Vec2 d) :
    P ⬝ᵥ ((c • X) *ᵥ P) = c * (P ⬝ᵥ (X *ᵥ P)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem dot_self_nonneg (p : PDE.Vec d) : 0 ≤ p ⬝ᵥ p :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)

private theorem sumElim_split (P : Vec2 d) :
    Sum.elim (P ∘ Sum.inl) (P ∘ Sum.inr) = P := by
  funext i
  cases i <;> rfl

private theorem quadratic_excess_iff {X : Mat2 d} (hX : X.IsSymm)
    {σ e : ℝ} (hσ : 0 < σ) (he : 0 ≤ e) :
    matrixExcess X σ ≤ e ↔
      ∀ p q : PDE.Vec d, vec2 p q ⬝ᵥ (X *ᵥ vec2 p q) ≤ (1 + e) * loadEnergy σ p q := by
  rw [matrixExcess_le_iff hX hσ he]
  constructor
  · intro h p q
    have hP := quadratic_of_posSemidef h (vec2 p q)
    rw [quadratic_sub, quadratic_smul, sub_nonneg] at hP
    exact hP
  · intro h
    have hsym : (((1 + e) • bSigma σ) - X).IsSymm :=
      ((isSymm_bSigma σ).smul (1 + e)).sub hX
    refine posSemidef_of_quadratic hsym fun P => ?_
    rw [quadratic_sub, quadratic_smul, sub_nonneg]
    change P ⬝ᵥ (X *ᵥ P) ≤ (1 + e) * (P ⬝ᵥ (Construction.bSigma σ *ᵥ P))
    simpa only [loadEnergy, vec2_eq_sumElim, sumElim_split] using h (P ∘ Sum.inl) (P ∘ Sum.inr)

/-- The first inequality of `e.en.shift` (Section 12), with the same load energy
and perturbation size. -/
theorem matrixExcess_le_add_of_quadratic_perturbation {Xplus Xminus : Mat2 d}
    (hplus : Matrix.PosDef Xplus) (hminus : Matrix.PosDef Xminus) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 ≤ κ)
    (h : ∀ p q : PDE.Vec d,
      |vec2 p q ⬝ᵥ ((Xplus - Xminus) *ᵥ vec2 p q)| ≤ κ * loadEnergy σ p q) :
    matrixExcess Xplus σ ≤ matrixExcess Xminus σ + κ := by
  have hminus' := Matrix.isHermitian_iff_isSymm.mp hminus.1
  have hplus' := Matrix.isHermitian_iff_isSymm.mp hplus.1
  have he : 0 ≤ matrixExcess Xminus σ := le_max_right _ _
  apply (quadratic_excess_iff hplus' hσ (add_nonneg he hκ)).2
  intro p q
  have h₁ := (quadratic_excess_iff hminus' hσ he).1 le_rfl p q
  have h₂ := (le_abs_self _).trans (h p q)
  rw [quadratic_sub] at h₂
  calc
    _ ≤ (1 + matrixExcess Xminus σ) * loadEnergy σ p q + κ * loadEnergy σ p q := by
      linarith only [h₁, h₂]
    _ = _ := by ring

private theorem loadEnergy_le_exp_abs_log {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (p q : PDE.Vec d) :
    loadEnergy σ p q ≤ Real.exp |Real.log (σ' / σ)| * loadEnergy σ' p q := by
  have hratio : 0 < σ' / σ := div_pos hσ' hσ
  have hforward : σ' / σ ≤ Real.exp |Real.log (σ' / σ)| := by
    calc
      σ' / σ = Real.exp (Real.log (σ' / σ)) := (Real.exp_log hratio).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_abs_self _)
  have hback : σ / σ' ≤ Real.exp |Real.log (σ' / σ)| := by
    have h := Real.exp_le_exp.mpr (neg_le_abs (Real.log (σ' / σ)))
    rwa [Real.exp_neg, Real.exp_log hratio, inv_div] at h
  have h₁ : σ ≤ Real.exp |Real.log (σ' / σ)| * σ' := (div_le_iff₀ hσ').mp hback
  have h₂ : σ⁻¹ ≤ Real.exp |Real.log (σ' / σ)| * σ'⁻¹ := by
    calc
      σ⁻¹ = (σ' / σ) * σ'⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hforward (inv_nonneg.mpr hσ'.le)
  change Sum.elim p q ⬝ᵥ (bSigma σ *ᵥ Sum.elim p q) ≤
    Real.exp |Real.log (σ' / σ)| * (Sum.elim p q ⬝ᵥ (bSigma σ' *ᵥ Sum.elim p q))
  rw [dotProduct_bSigma_mulVec, dotProduct_bSigma_mulVec, mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (dot_self_nonneg p))
    (mul_le_mul_of_nonneg_right h₂ (dot_self_nonneg q))

/-- The second inequality of `e.en.shift` (Section 12), at the new reference scalar. -/
theorem one_add_matrixExcess_le_shift {X : Mat2 d} (hX : Matrix.PosDef X) {σ σ' : ℝ}
    (hσ : 0 < σ) (hσ' : 0 < σ') :
    1 + matrixExcess X σ' ≤ Real.exp |Real.log (σ' / σ)| * (1 + matrixExcess X σ) := by
  have hsym := Matrix.isHermitian_iff_isSymm.mp hX.1
  have he : 0 ≤ matrixExcess X σ := le_max_right _ _
  let c := Real.exp |Real.log (σ' / σ)|
  have hc : 1 ≤ c := Real.one_le_exp (abs_nonneg _)
  have he' : 0 ≤ c * (1 + matrixExcess X σ) - 1 := by
    have h := mul_le_mul hc (show 1 ≤ 1 + matrixExcess X σ by linarith only [he])
      zero_le_one (zero_le_one.trans hc)
    linarith only [h]
  have hbound := (quadratic_excess_iff hsym hσ' he').2 (fun p q => by
    have h₁ := (quadratic_excess_iff hsym hσ he).1 le_rfl p q
    have h₂ := loadEnergy_le_exp_abs_log hσ hσ' p q
    calc
      _ ≤ (1 + matrixExcess X σ) * loadEnergy σ p q := h₁
      _ ≤ (1 + matrixExcess X σ) * (c * loadEnergy σ' p q) :=
        mul_le_mul_of_nonneg_left h₂ (add_nonneg zero_le_one he)
      _ = _ := by ring)
  linarith only [hbound]

end IsotropicDrift.Foundations.EnergyCore

end
