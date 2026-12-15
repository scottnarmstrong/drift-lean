/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squaring and summing the coordinate estimates

This is the finite sum in Section 11.
-/

public section

namespace IsotropicDrift.Foundations.ConstitutiveCore

private theorem sq_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private theorem sq_le_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs a]
  exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg ((abs_nonneg a).trans h)])

/-- Sum the signed coordinate estimates of Section 11 with the three energy
budgets kept explicit. -/
theorem sqrt_sum_coord_sq_le {d : ℕ} {ι : Type*} (Z : Finset ι)
    (g : ι → Fin d → ℝ) (P S F : ι → ℝ)
    {A α β γ : ℝ} (hA : 0 ≤ A) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hP : ∀ z ∈ Z, 0 ≤ P z) (hS : ∀ z ∈ Z, 0 ≤ S z) (hF : ∀ z ∈ Z, 0 ≤ F z)
    (h : ∀ z ∈ Z, ∀ i, |g z i| ≤
      A * (α * Real.sqrt (P z) + β * Real.sqrt (S z) + γ * Real.sqrt (F z))) :
    Real.sqrt (∑ z ∈ Z, ∑ i, (g z i) ^ 2) ≤ A * Real.sqrt (3 * (d : ℝ)) *
      (α * Real.sqrt (∑ z ∈ Z, P z) + β * Real.sqrt (∑ z ∈ Z, S z) +
        γ * Real.sqrt (∑ z ∈ Z, F z)) := by
  have hc : ∀ z ∈ Z, ∀ i, (g z i) ^ 2 ≤ 3 * A ^ 2 * (α ^ 2 * P z + β ^ 2 * S z + γ ^ 2 * F z) := by
    intro z hz i
    refine (sq_le_of_abs_le (h z hz i)).trans ?_
    have h₀ := mul_le_mul_of_nonneg_left
      (sq_three_le (α * Real.sqrt (P z)) (β * Real.sqrt (S z)) (γ * Real.sqrt (F z))) (sq_nonneg A)
    simp only [mul_pow, Real.sq_sqrt (hP z hz), Real.sq_sqrt (hS z hz), Real.sq_sqrt (hF z hz)]
      at h₀ ⊢
    exact h₀.trans_eq (by ring)
  have he : (∑ z ∈ Z, ∑ i, (g z i) ^ 2) ≤
      (3 * (d : ℝ)) * A ^ 2 * (α ^ 2 * ∑ z ∈ Z, P z) +
      (3 * (d : ℝ)) * A ^ 2 * (β ^ 2 * ∑ z ∈ Z, S z) +
      (3 * (d : ℝ)) * A ^ 2 * (γ ^ 2 * ∑ z ∈ Z, F z) := by
    calc
      _ ≤ ∑ z ∈ Z, ∑ _i : Fin d, 3 * A ^ 2 * (α ^ 2 * P z + β ^ 2 * S z + γ ^ 2 * F z) :=
        Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun i _ => hc z hz i
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum, Finset.sum_add_distrib]
        ring
  let a := α * Real.sqrt (∑ z ∈ Z, P z)
  let b := β * Real.sqrt (∑ z ∈ Z, S z)
  let c := γ * Real.sqrt (∑ z ∈ Z, F z)
  have ha : 0 ≤ a := mul_nonneg hα (Real.sqrt_nonneg _)
  have hb : 0 ≤ b := mul_nonneg hβ (Real.sqrt_nonneg _)
  have hc₀ : 0 ≤ c := mul_nonneg hγ (Real.sqrt_nonneg _)
  have hsum : a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by
    nlinarith only [mul_nonneg ha hb, mul_nonneg ha hc₀, mul_nonneg hb hc₀]
  have hPN := Finset.sum_nonneg hP
  have hSN := Finset.sum_nonneg hS
  have hFN := Finset.sum_nonneg hF
  have hd : 0 ≤ 3 * (d : ℝ) := by positivity
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hA (Real.sqrt_nonneg _))
    (add_nonneg (add_nonneg ha hb) hc₀))
  rw [Real.sq_sqrt (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun i _ => sq_nonneg (g z i)),
    mul_pow, mul_pow, Real.sq_sqrt hd]
  calc
    _ ≤ (3 * (d : ℝ)) * A ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      refine he.trans_eq ?_
      dsimp only [a, b, c]
      simp only [mul_pow, Real.sq_sqrt hPN, Real.sq_sqrt hSN, Real.sq_sqrt hFN]
      ring
    _ ≤ _ := by
      rw [mul_comm (A ^ 2)]
      exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hd (sq_nonneg _))

end IsotropicDrift.Foundations.ConstitutiveCore
