/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Scales.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Absorbing `2^{C(n+10)²}` into a power of `r_n` (Section 11)

`m_n` grows exponentially (`m_{n+1} ≥ (1 + τ/2) m_n`), so at a large base scale
`Q 2^{C(n+10)²} ≤ r_n^c` for every `n`.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A polynomial is bounded by an exponential. -/
theorem poly_le_exp {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ((n : ℝ) + 10) ^ 2 ≤ A * (1 + t) ^ n := by
  set a : ℝ := Real.log (1 + t) / 2 with ha
  have hlog : 0 < Real.log (1 + t) := Real.log_pos (by linarith only [ht])
  have hapos : 0 < a := by positivity
  set b : ℝ := min 1 a with hb
  have hbpos : 0 < b := lt_min one_pos hapos
  refine ⟨100 / b ^ 2, by positivity, fun n => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hexp : (1 + t) ^ n = Real.exp (a * n) ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (a * n) = Real.log (1 + t) * n by
      rw [ha]; push_cast; ring, Real.exp_mul, Real.exp_log (by linarith only [ht]),
      Real.rpow_natCast]
  have h1 : 1 + a * n ≤ Real.exp (a * n) := by linarith only [Real.add_one_le_exp (a * n)]
  have h2 : b * (1 + n) ≤ 1 + a * n := by
    have hb1 : b ≤ 1 := min_le_left _ _
    have hba : b ≤ a := min_le_right _ _
    nlinarith only [hb1, hba, hn0, hbpos]
  have h3 : (b * (1 + n)) ^ 2 ≤ Real.exp (a * n) ^ 2 := by
    have : 0 ≤ b * (1 + n) := by positivity
    exact pow_le_pow_left₀ this (h2.trans h1) 2
  rw [hexp]
  have h4 : ((n : ℝ) + 10) ^ 2 ≤ 100 * (1 + n) ^ 2 := by nlinarith only [hn0]
  calc ((n : ℝ) + 10) ^ 2 ≤ 100 * (1 + n) ^ 2 := h4
    _ = 100 / b ^ 2 * (b * (1 + n)) ^ 2 := by field_simp
    _ ≤ 100 / b ^ 2 * Real.exp (a * n) ^ 2 := by gcongr

/-- **Exponential absorption** (Section 11): at a large base scale, `Q 2^{C(n+10)²} ≤ r_n^c`. -/
theorem exists_exp_absorb {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α) {c : ℝ} (hc : 0 < c)
    (Q Cc : ℝ) (hCc : 0 ≤ Cc) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      Q * (2 : ℝ) ^ (Cc * ((n : ℝ) + 10) ^ 2) ≤ S.r n ^ c := by
  have hτ : 0 < K.tau α := hierarchy_tau_pos hα
  obtain ⟨A, hA, hpoly⟩ := poly_le_exp (t := K.tau α / 2) (by positivity)
  set Q' : ℝ := max Q 1 with hQ'
  have hQ'1 : 1 ≤ Q' := le_max_right _ _
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set X : ℝ := Real.log Q' + Cc * Real.log 2 * A with hX
  refine ⟨⌈X / (c * Real.log 3)⌉₊, fun S hS n => ?_⟩
  have hm : (1 + K.tau α / 2) ^ n * (S.mBase : ℝ) ≤ S.m n := by
    unfold ScaleParameters.m
    rw [mShifted_eq_exponent]
    have h := (Scales.exponent_iterate (m₀ := S.mBase) (by positivity : 0 ≤ K.tau α) 0 (n + 2)
      (by omega)).1
    have h0 : Scales.exponent (K.tau α) S.mBase 0 = S.mBase := rfl
    rw [h0] at h
    have hge : (1 + K.tau α / 2) ^ n ≤ (1 + K.tau α / 2) ^ (n + 2) :=
      pow_le_pow_right₀ (by linarith only [hτ]) (by omega)
    have hmb : (0 : ℝ) ≤ S.mBase := Nat.cast_nonneg _
    have h' : (1 + K.tau α / 2) ^ n * (S.mBase : ℝ) ≤
        (1 + K.tau α / 2) ^ (n + 2) * (S.mBase : ℝ) := by gcongr
    exact_mod_cast h'.trans (by simpa using h)
  have hXle : X ≤ c * Real.log 3 * S.mBase := by
    have : X / (c * Real.log 3) ≤ S.mBase :=
      (Nat.le_ceil _).trans (by exact_mod_cast hS)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have hq1 : 1 ≤ (1 + K.tau α / 2) ^ n := one_le_pow₀ (by linarith only [hτ])
  have hexp : S.r n ^ c = Real.exp (c * Real.log 3 * S.m n) := by
    unfold ScaleParameters.r
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  have hQ2 : Q * (2 : ℝ) ^ (Cc * ((n : ℝ) + 10) ^ 2) ≤ Q' * (2 : ℝ) ^ (Cc * ((n : ℝ) + 10) ^ 2) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine hQ2.trans ?_
  rw [hexp]
  have hpos : 0 < Q' * (2 : ℝ) ^ (Cc * ((n : ℝ) + 10) ^ 2) := by positivity
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num)]
  have hP := hpoly n
  have hlogQ : 0 ≤ Real.log Q' := Real.log_nonneg hQ'1
  have hCl : 0 ≤ Cc * Real.log 2 := by positivity
  calc Real.log Q' + Cc * ((n : ℝ) + 10) ^ 2 * Real.log 2
      ≤ Real.log Q' + Cc * Real.log 2 * (A * (1 + K.tau α / 2) ^ n) := by
        have := mul_le_mul_of_nonneg_left hP hCl
        nlinarith only [this]
    _ ≤ (Real.log Q' + Cc * Real.log 2 * A) * (1 + K.tau α / 2) ^ n := by
        have : 0 ≤ Cc * Real.log 2 * A := by positivity
        nlinarith only [hq1, hlogQ, this]
    _ = X * (1 + K.tau α / 2) ^ n := by rw [hX]
    _ ≤ (c * Real.log 3 * S.mBase) * (1 + K.tau α / 2) ^ n :=
        mul_le_mul_of_nonneg_right hXle (by positivity)
    _ ≤ c * Real.log 3 * S.m n := by
        have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ c * Real.log 3)
        nlinarith only [this]

end IsotropicDrift.Construction

end
