/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import IsotropicDrift.Foundations.HarnackTools.Constants

/-! # The coefficient of `e.harnack.rec` along the Moser exponents (Section 9)

For `t = t_j` with `|t_j| Θ ≤ κ^j`, `|t_j - 1| ≥ c`, and `η_E, η_I ≤ Θ`:
`(1 + η_E² + η_I²) M_t ≤ B κ^{4j}`, `B = 6(1 + c⁻²)`, and the bracket
`C₀[(1+M_t)/Δ² + (M_t η_E²)³ + (M_t η_I²)²]` at the gap `Δ = 2^{-(j+1)}Δ₀` is at most
`K^{1+j} Δ₀^{-2}` with `K = 8 C₀ B³ κ^{12}`.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

private theorem bigM_le {t c : ℝ} (hc : 0 < c) (h : c ≤ |t - 1|) :
    harnackBigM t ≤ (1 + c⁻¹ ^ 2) * (t ^ 2 * (1 + t ^ 2)) := by
  unfold harnackBigM
  have hinv : ((t - 1) ^ 2)⁻¹ ≤ c⁻¹ ^ 2 := by
    rw [← sq_abs (t - 1), ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hc h) 2
  have : 0 ≤ t ^ 2 * (1 + t ^ 2) := by positivity
  nlinarith

private theorem eta_bound {t Θ ηE ηI κ : ℝ} {j : ℕ} (hκ : 1 ≤ κ) (hΘ : 1 ≤ Θ) (hE : 0 ≤ ηE)
    (hI : 0 ≤ ηI) (hEΘ : ηE ≤ Θ) (hIΘ : ηI ≤ Θ) (ht : |t| * Θ ≤ κ ^ j) :
    (1 + ηE ^ 2 + ηI ^ 2) * (t ^ 2 * (1 + t ^ 2)) ≤ 6 * κ ^ (4 * j) := by
  have hk1 : 1 ≤ κ ^ j := one_le_pow₀ hκ
  have ht2 : t ^ 2 * Θ ^ 2 ≤ κ ^ (2 * j) := by
    have := pow_le_pow_left₀ (by positivity) ht 2
    rw [mul_pow, sq_abs] at this
    rw [pow_mul']; exact this
  have ht3 : t ^ 2 ≤ κ ^ (2 * j) := by
    have : t ^ 2 ≤ t ^ 2 * Θ ^ 2 := le_mul_of_one_le_right (sq_nonneg t) (by nlinarith)
    exact this.trans ht2
  have hk2 : 1 ≤ κ ^ (2 * j) := one_le_pow₀ hκ
  have hΘ2 : 1 ≤ Θ ^ 2 := by nlinarith
  have h1 : 1 + ηE ^ 2 + ηI ^ 2 ≤ 3 * Θ ^ 2 := by
    nlinarith [pow_le_pow_left₀ hE hEΘ 2, pow_le_pow_left₀ hI hIΘ 2]
  calc (1 + ηE ^ 2 + ηI ^ 2) * (t ^ 2 * (1 + t ^ 2)) ≤ 3 * Θ ^ 2 * (t ^ 2 * (1 + t ^ 2)) := by
        gcongr
    _ = 3 * (t ^ 2 * Θ ^ 2) * (1 + t ^ 2) := by ring
    _ ≤ 3 * κ ^ (2 * j) * (1 + κ ^ (2 * j)) := by gcongr
    _ ≤ 6 * κ ^ (4 * j) := by
        have : κ ^ (4 * j) = κ ^ (2 * j) * κ ^ (2 * j) := by rw [← pow_add]; congr 1; ring
        nlinarith

/-- `(1 + η_E² + η_I²) M_t ≤ B κ^{4j}`. -/
theorem harnack_eta_bigM_le {t c Θ ηE ηI κ : ℝ} {j : ℕ} (hc : 0 < c) (hκ : 1 ≤ κ) (hΘ : 1 ≤ Θ)
    (hE : 0 ≤ ηE) (hI : 0 ≤ ηI) (hEΘ : ηE ≤ Θ) (hIΘ : ηI ≤ Θ) (ht : |t| * Θ ≤ κ ^ j)
    (hct : c ≤ |t - 1|) :
    (1 + ηE ^ 2 + ηI ^ 2) * harnackBigM t ≤ 6 * (1 + c⁻¹ ^ 2) * κ ^ (4 * j) := by
  have h1 := bigM_le hc hct
  have h2 := eta_bound (j := j) hκ hΘ hE hI hEΘ hIΘ ht
  calc (1 + ηE ^ 2 + ηI ^ 2) * harnackBigM t
      ≤ (1 + ηE ^ 2 + ηI ^ 2) * ((1 + c⁻¹ ^ 2) * (t ^ 2 * (1 + t ^ 2))) := by gcongr
    _ = (1 + c⁻¹ ^ 2) * ((1 + ηE ^ 2 + ηI ^ 2) * (t ^ 2 * (1 + t ^ 2))) := by ring
    _ ≤ (1 + c⁻¹ ^ 2) * (6 * κ ^ (4 * j)) := by gcongr
    _ = 6 * (1 + c⁻¹ ^ 2) * κ ^ (4 * j) := by ring

private theorem sum_bound {B P Y M x y N : ℝ} (hB : 6 ≤ B) (hP : 1 ≤ P) (hY : 1 ≤ Y) (hN : 1 ≤ N)
    (hMP : M ≤ B * P) (hx : 0 ≤ x) (hxB : x ≤ B * P) (hy : 0 ≤ y) (hyB : y ≤ B * P) :
    (1 + M) * (4 * N) * Y + x ^ 3 + y ^ 2 ≤ 10 * B ^ 3 * (N * P ^ 3) * Y := by
  have hB0 : 0 < B := by linarith
  have hBP1 : 1 ≤ B * P := by nlinarith
  have hBP : B * P ≤ B ^ 3 * P ^ 3 := by
    have h1 : B * P ≤ (B * P) ^ 3 := le_self_pow₀ hBP1 (by norm_num)
    rwa [mul_pow] at h1
  have hQ : 0 ≤ B ^ 3 * P ^ 3 := by positivity
  have hT1 : (1 + M) * (4 * N) * Y ≤ 8 * B ^ 3 * (N * P ^ 3) * Y := by
    have h1 : 1 + M ≤ 2 * (B * P) := by linarith
    have h2 : (1 + M) * (4 * N) ≤ 2 * (B * P) * (4 * N) := by gcongr
    have h3 : 2 * (B * P) * (4 * N) ≤ 8 * (B ^ 3 * P ^ 3) * N := by nlinarith
    calc (1 + M) * (4 * N) * Y ≤ 8 * (B ^ 3 * P ^ 3) * N * Y :=
          mul_le_mul_of_nonneg_right (h2.trans h3) (by linarith)
      _ = _ := by ring
  have hT2 : x ^ 3 ≤ B ^ 3 * (N * P ^ 3) * Y := by
    have h1 : x ^ 3 ≤ (B * P) ^ 3 := pow_le_pow_left₀ hx hxB 3
    have h2 : (B * P) ^ 3 = B ^ 3 * P ^ 3 := mul_pow _ _ _
    have h3 : B ^ 3 * P ^ 3 ≤ B ^ 3 * (N * P ^ 3) * Y := by
      calc B ^ 3 * P ^ 3 = B ^ 3 * (1 * P ^ 3) * 1 := by ring
        _ ≤ B ^ 3 * (N * P ^ 3) * Y := by gcongr
    exact h1.trans (h2 ▸ h3)
  have hT3 : y ^ 2 ≤ B ^ 3 * (N * P ^ 3) * Y := by
    have h1 : y ^ 2 ≤ (B * P) ^ 2 := pow_le_pow_left₀ hy hyB 2
    have h2 : (B * P) ^ 2 ≤ (B * P) ^ 3 := pow_le_pow_right₀ hBP1 (by norm_num)
    have h3 : (B * P) ^ 3 = B ^ 3 * P ^ 3 := mul_pow _ _ _
    have h4 : B ^ 3 * P ^ 3 ≤ B ^ 3 * (N * P ^ 3) * Y := by
      calc B ^ 3 * P ^ 3 = B ^ 3 * (1 * P ^ 3) * 1 := by ring
        _ ≤ B ^ 3 * (N * P ^ 3) * Y := by gcongr
    exact h1.trans (h2.trans (h3 ▸ h4))
  linarith

private theorem K_bound {B C₀ κ : ℝ} {j : ℕ} (hB : 6 ≤ B) (hC₀ : 1 ≤ C₀) (hκ : 1 ≤ κ) :
    10 * C₀ * B ^ 3 * (4 * κ ^ 12) ^ j ≤ (40 * C₀ * B ^ 3 * κ ^ 12) ^ (1 + j) := by
  have hκ12 : 1 ≤ κ ^ 12 := one_le_pow₀ hκ
  have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ (by linarith)
  set A := 10 * C₀ * B ^ 3 with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  set R := 4 * κ ^ 12 with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hK : 40 * C₀ * B ^ 3 * κ ^ 12 = A * R := by rw [hA, hR]; ring
  rw [hK, mul_pow A R (1 + j), pow_add A, pow_one]
  have h1 : 1 ≤ A ^ j := one_le_pow₀ hA1
  have h2 : R ^ j ≤ R * R ^ j := le_mul_of_one_le_left (by positivity) hR1
  calc A * R ^ j ≤ A * (A ^ j * R ^ j) := by
        gcongr; exact le_mul_of_one_le_left (by positivity) h1
    _ ≤ A * (A ^ j * (R * R ^ j)) := by gcongr
    _ = _ := by rw [pow_add R, pow_one]; ring

/-- The coefficient of `e.harnack.rec` at the gap `2^{-(j+1)}Δ₀` is at most
`K^{1+j} Δ₀^{-2}`, `K = 40 C₀ B³ κ^{12}`, `B = 6(1 + c⁻²)` (`Δ₀ ≤ 1`). -/
theorem harnack_rec_bracket_le {t c Θ ηE ηI κ C₀ Δ₀ : ℝ} {j : ℕ} (hc : 0 < c) (hκ : 1 ≤ κ)
    (hΘ : 1 ≤ Θ) (hE : 0 ≤ ηE) (hI : 0 ≤ ηI) (hEΘ : ηE ≤ Θ) (hIΘ : ηI ≤ Θ)
    (ht : |t| * Θ ≤ κ ^ j) (hct : c ≤ |t - 1|) (hC₀ : 1 ≤ C₀) (hΔ : 0 < Δ₀) (hΔ1 : Δ₀ ≤ 1) :
    C₀ * ((1 + harnackBigM t) / ((1 / 2) ^ (j + 1) * Δ₀) ^ 2 + (harnackBigM t * ηE ^ 2) ^ 3 +
        (harnackBigM t * ηI ^ 2) ^ 2) ≤
      (40 * C₀ * (6 * (1 + c⁻¹ ^ 2)) ^ 3 * κ ^ 12) ^ (1 + j) * Δ₀ ^ (-(2 : ℝ)) := by
  set B := 6 * (1 + c⁻¹ ^ 2) with hB
  have hB6 : 6 ≤ B := by rw [hB]; nlinarith [sq_nonneg c⁻¹]
  have hkey := harnack_eta_bigM_le (j := j) hc hκ hΘ hE hI hEΘ hIΘ ht hct
  have hM0 : 0 ≤ harnackBigM t := by unfold harnackBigM; positivity
  set M := harnackBigM t
  set P := κ ^ (4 * j) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ hκ
  have hη : 1 ≤ 1 + ηE ^ 2 + ηI ^ 2 := by nlinarith [sq_nonneg ηE, sq_nonneg ηI]
  have hMP : M ≤ B * P := by
    have : M ≤ (1 + ηE ^ 2 + ηI ^ 2) * M := le_mul_of_one_le_left hM0 hη
    exact this.trans hkey
  have hME : M * ηE ^ 2 ≤ B * P := by
    have : M * ηE ^ 2 ≤ (1 + ηE ^ 2 + ηI ^ 2) * M := by nlinarith [mul_nonneg hM0 (sq_nonneg ηI)]
    exact this.trans hkey
  have hMI : M * ηI ^ 2 ≤ B * P := by
    have : M * ηI ^ 2 ≤ (1 + ηE ^ 2 + ηI ^ 2) * M := by nlinarith [mul_nonneg hM0 (sq_nonneg ηE)]
    exact this.trans hkey
  have hY : Δ₀ ^ (-(2 : ℝ)) = (Δ₀ ^ 2)⁻¹ := by rw [Real.rpow_neg hΔ.le, Real.rpow_two]
  set Y := (Δ₀ ^ 2)⁻¹ with hYdef
  have hY1 : 1 ≤ Y := by
    rw [hYdef]; exact (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hΔ.le hΔ1)
  rw [hY]
  have e1 : (1 + M) / ((1 / 2) ^ (j + 1) * Δ₀) ^ 2 = (1 + M) * (4 * 4 ^ j) * Y := by
    have h : ((1 / 2 : ℝ) ^ (j + 1) * Δ₀) ^ 2 = Δ₀ ^ 2 / (4 * 4 ^ j) := by
      have : ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 = 1 / (4 * 4 ^ j) := by
        rw [← pow_mul, mul_comm (j + 1) 2, pow_mul, pow_succ]
        have : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
        rw [this, one_div, one_div, inv_pow, ← mul_inv, mul_comm]
      rw [mul_pow, this]; ring
    rw [h, hYdef]; field_simp
  have hN : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  have hsum := sum_bound hB6 hP1 hY1 hN hMP (mul_nonneg hM0 (sq_nonneg ηE)) hME
    (mul_nonneg hM0 (sq_nonneg ηI)) hMI
  have hP3 : (4 : ℝ) ^ j * P ^ 3 = (4 * κ ^ 12) ^ j := by
    rw [hP, ← pow_mul, mul_pow, ← pow_mul]; congr 2; ring
  have hsum' : (1 + M) * (4 * 4 ^ j) * Y + (M * ηE ^ 2) ^ 3 + (M * ηI ^ 2) ^ 2 ≤
      10 * B ^ 3 * (4 * κ ^ 12) ^ j * Y := by
    rw [← hP3]; exact hsum
  rw [e1]
  calc C₀ * ((1 + M) * (4 * 4 ^ j) * Y + (M * ηE ^ 2) ^ 3 + (M * ηI ^ 2) ^ 2)
      ≤ C₀ * (10 * B ^ 3 * (4 * κ ^ 12) ^ j * Y) := by gcongr
    _ = (10 * C₀ * B ^ 3 * (4 * κ ^ 12) ^ j) * Y := by ring
    _ ≤ (40 * C₀ * B ^ 3 * κ ^ 12) ^ (1 + j) * Y := by
        gcongr; exact K_bound hB6 hC₀ hκ

end IsotropicDrift.Foundations.HarnackTools
