/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Proofs.UpdateCleanCell.ExponentFacts
public import IsotropicDrift.Proofs.UpdateCleanCell.RealNumerics
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The scale thresholds of the clean-cell estimate

For a large base exponent `m_base` the exponents `a = m_{n-2}`, `b = m_{n-1}`, `c = m_n` satisfy
the hypotheses of `ExpData` for every stage `n`, `δ₁ a ≥ 1`, and `3 C_d^{n+1} ≤ r_n^{0.01 τ}`
(Section 11: `40h ≤ H`, `22u_* < h`, the size of `κ`).
-/

public section

open Filter

namespace IsotropicDrift.UpdateCleanCell

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem tau_le_sixteenth (K : DimensionalConstants d) (α : ℝ) : K.tau α ≤ 1 / 16 :=
  min_le_left _ _

/-- The thresholds on the base exponent: for `m_base ≥ M` and every stage `n`, the exponent
inequalities hold, `δ₁ m_{n-2} ≥ 1`, `3 C_d^{n+1} ≤ (3^{m_n})^{0.01 τ}` and `40 ≤ m_base`. -/
theorem exists_cleanCell_threshold (hd : 3 ≤ d) (hα : 1 < α) {cD : ℝ} (hcD : 1 ≤ cD) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → 40 ≤ S.mBase ∧ ∀ n : ℕ,
      ExpData (K.tau α) (S.mShifted n) (S.mShifted (n + 1)) (S.mShifted (n + 2)) ∧
      1 ≤ K.delta1 α * (S.mShifted n) ∧
      3 * cD ^ (n + 1) ≤ ((3 : ℝ) ^ S.mShifted (n + 2)) ^ (0.01 * K.tau α) := by
  have ht : 0 < K.tau α := Construction.hierarchy_tau_pos hα
  have ht1 := tau_le_sixteenth K α
  set t := K.tau α with htdef
  set L := Real.logb 3 cD with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) hcD
  set N : ℝ := (nSub d : ℝ) with hN
  have hN1 : 1 ≤ N := by
    have : 1 ≤ nSub d := by unfold nSub; omega
    rw [hN]
    exact_mod_cast this
  set Q : ℝ := 200 * N + 8 + 200 * (1 + L) with hQ
  refine ⟨max 40 ⌈Q / t ^ 2⌉₊, fun S hS => ?_⟩
  have h40 : 40 ≤ S.mBase := (le_max_left _ _).trans hS
  have hSQ : Q / t ^ 2 ≤ (S.mBase : ℝ) := by
    have := (Nat.le_ceil (Q / t ^ 2)).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hS))
    exact this
  have hQm : Q ≤ t ^ 2 * S.mBase := by
    rw [div_le_iff₀ (by positivity)] at hSQ
    linarith only [hSQ]
  have hQ1 : Q ≤ t * S.mBase := by
    have : t ^ 2 * (S.mBase : ℝ) ≤ t * S.mBase := by
      have hm : (0 : ℝ) ≤ S.mBase := Nat.cast_nonneg _
      nlinarith only [mul_nonneg ht.le hm, ht1, ht]
    linarith only [hQm, this]
  refine ⟨h40, fun n => ?_⟩
  have hmono : ∀ j, (S.mBase : ℝ) ≤ S.mShifted j := fun j => by
    have := mBase_mul_le_mShifted S ht.le j
    have hm : (0 : ℝ) ≤ S.mBase := Nat.cast_nonneg _
    nlinarith only [this, mul_nonneg (mul_nonneg hm (Nat.cast_nonneg (α := ℝ) j)) ht.le]
  have hA : (S.mBase : ℝ) ≤ S.mShifted n := hmono n
  have hQN : 200 * N + 8 ≤ t * S.mBase := by
    have : 0 ≤ 200 * (1 + L) := by positivity
    linarith only [hQ1, this]
  have hdata : ExpData t (S.mShifted n) (S.mShifted (n + 1)) (S.mShifted (n + 2)) :=
    ⟨ht, ht1, by nlinarith only [hQN, hA, ht, hN1],
      growth_le_mShifted_succ S n, mShifted_succ_le_growth S ht.le n,
      growth_le_mShifted_succ S (n + 1), mShifted_succ_le_growth S ht.le (n + 1)⟩
  refine ⟨hdata, ?_, ?_⟩
  · have hδ : K.delta1 α = t / (200 * N) := rfl
    rw [hδ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [hQN, hA, ht, hN1]
  · have hC := mBase_mul_le_mShifted S ht.le (n + 2)
    have hm : (0 : ℝ) ≤ S.mBase := Nat.cast_nonneg _
    have hcpos : 0 < cD := lt_of_lt_of_le one_pos hcD
    have hcD3 : cD = (3 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hcpos).symm
    have hcn : cD ^ (n + 1) = (3 : ℝ) ^ (L * (n + 1 : ℕ)) := by
      rw [hcD3, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : 1 + L * ((n + 1 : ℕ) : ℝ) ≤ 0.01 * t * (S.mShifted (n + 2) : ℝ) := by
      rw [← htdef] at hC
      push_cast at hC ⊢
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have h1 : 1 + L ≤ 0.01 * t * (S.mBase : ℝ) := by
        have : 0 ≤ 200 * (1 + L) := by positivity
        nlinarith only [hQ1, hN1, hL0, hQ]
      have h2 : L * n ≤ 0.005 * (t ^ 2 * (S.mBase : ℝ)) * n := by
        refine mul_le_mul_of_nonneg_right ?_ hn
        nlinarith only [hQm, hQ, hL0, hN1]
      have h3 : 0.01 * t * (S.mBase : ℝ) * (1 + (n + 2) * t / 2) ≤
          0.01 * t * (S.mShifted (n + 2) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ 0.01 * t)
        linarith only [this]
      have h4 : 0.01 * t * (S.mBase : ℝ) * (1 + (n + 2) * t / 2) ≥
          0.01 * t * (S.mBase : ℝ) + 0.005 * (t ^ 2 * (S.mBase : ℝ)) * n := by
        have := mul_nonneg (mul_nonneg (mul_nonneg ht.le ht.le) hm) (by positivity : (0 : ℝ) ≤ 2 * 0.005)
        nlinarith only [this, hn, mul_nonneg (mul_nonneg ht.le ht.le) hm]
      linarith only [h1, h2, h3, h4]
    have e1 : 3 * cD ^ (n + 1) = (3 : ℝ) ^ (1 + L * ((n + 1 : ℕ) : ℝ)) := by
      rw [hcn, Real.rpow_add (by norm_num), Real.rpow_one]
    have e2 : ((3 : ℝ) ^ S.mShifted (n + 2)) ^ (0.01 * t) =
        (3 : ℝ) ^ (0.01 * t * (S.mShifted (n + 2) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end IsotropicDrift.UpdateCleanCell

end
