/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scales.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Entrance bounds for the scale sequence

The natural index is shifted by two from the paper. In particular the
eight-step comparison applies at natural index eight.
-/

public section

namespace IsotropicDrift.Scales

variable {τ : ℝ} {m₀ : ℕ}

private theorem three_pos : (0 : ℝ) < 3 := by norm_num

private theorem three_rpow_mono : Monotone (fun x : ℝ => (3 : ℝ) ^ x) :=
  fun _ _ h => Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem ratio_bounds (hτ : 0 < τ) (hm : 0 < m₀) (n : ℕ) :
    radius τ m₀ n ^ (τ / 2) ≤ scaleRatio τ m₀ n ∧
      scaleRatio τ m₀ n ≤ 3 * radius τ m₀ n ^ (τ / 2) := by
  obtain ⟨hl, hu⟩ := exponent_step_bounds (m₀ := m₀) hτ.le n
  have hn := (exponent_strictMono hτ hm (Nat.lt_succ_self n)).le
  simp only [radius, scaleRatio, ← Real.rpow_natCast, ← Real.rpow_mul three_pos.le,
    Nat.cast_sub hn]
  have h3 (x : ℝ) : 3 * (3 : ℝ) ^ x = (3 : ℝ) ^ (1 + x) := by
    rw [Real.rpow_add three_pos, Real.rpow_one]
  rw [h3]
  constructor
  · exact three_rpow_mono (by linarith only [hl])
  · exact three_rpow_mono (by linarith only [hu])

theorem radius_growth (hτ : 0 ≤ τ) (n : ℕ) :
    radius τ m₀ (n + 1) ≤ 3 * radius τ m₀ n ^ (1 + τ / 2) := by
  have h := (exponent_step_bounds (m₀ := m₀) hτ n).2
  simp only [radius, ← Real.rpow_natCast, ← Real.rpow_mul three_pos.le]
  have h3 (x : ℝ) : 3 * (3 : ℝ) ^ x = (3 : ℝ) ^ (1 + x) := by
    rw [Real.rpow_add three_pos, Real.rpow_one]
  rw [h3]
  exact three_rpow_mono (by linarith only [h])

private theorem eight_lower (hτ : 0 ≤ τ) :
    1 - 4 * τ ≤ ((1 + τ / 2) ^ 8)⁻¹ := by
  have ha : 0 < 1 + τ / 2 := by positivity
  have h : 1 - τ / 2 ≤ (1 + τ / 2)⁻¹ := by
    rw [← one_mul ((1 + τ / 2)⁻¹), le_mul_inv_iff₀ ha]
    nlinarith only [sq_nonneg τ]
  have hb := one_add_mul_sub_le_pow (a := (1 + τ / 2)⁻¹)
    (show -1 ≤ (1 + τ / 2)⁻¹ from (by norm_num : (-1 : ℝ) ≤ 0).trans
      (inv_nonneg.mpr ha.le)) 8
  norm_num at hb
  linarith only [h, hb]

private theorem eight_upper (hτ : 0 ≤ τ) (hτmax : τ ≤ 1 / 128) :
    ((1 + τ / 2) ^ 8)⁻¹ ≤ 1 - 3.92 * τ := by
  have ht : 0 ≤ 1 - 3.92 * τ := by linarith only [hτmax]
  have htrunc : 1 + 4 * τ + 7 * τ ^ 2 ≤ (1 + τ / 2) ^ 8 := by
    nlinarith only [pow_nonneg hτ 3, pow_nonneg hτ 4, pow_nonneg hτ 5,
      pow_nonneg hτ 6, pow_nonneg hτ 7, pow_nonneg hτ 8]
  have hcoef : 0 ≤ 0.08 - (8.68 + 27.44 / 128) * τ := by
    linarith only [hτmax]
  have hcubic := mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr hτmax)
  have hprod := mul_nonneg hτ hcoef
  rw [← one_mul (((1 + τ / 2) ^ 8)⁻¹),
    mul_inv_le_iff₀ (by positivity : 0 < (1 + τ / 2) ^ 8)]
  calc
    1 ≤ (1 - 3.92 * τ) * (1 + 4 * τ + 7 * τ ^ 2) := by
      nlinarith only [hcubic, hprod]
    _ ≤ (1 - 3.92 * τ) * (1 + τ / 2) ^ 8 :=
      mul_le_mul_of_nonneg_left htrunc ht

private theorem compare_eight (hτ : 0 ≤ τ) (hτmax : τ ≤ 1 / 128) (j : ℕ) :
    (3 : ℝ) ^ (-10 : ℝ) * radius τ m₀ (j + 8) ^ (1 - 4 * τ) ≤ radius τ m₀ j ∧
      radius τ m₀ j ≤ radius τ m₀ (j + 8) ^ (1 - 3.92 * τ) := by
  obtain ⟨hl, hu⟩ := exponent_iterate (m₀ := m₀) hτ j 8 (by decide)
  norm_num at hl hu
  let a : ℝ := 1 + τ / 2
  have ha : 1 ≤ a := by dsimp [a]; linarith only [hτ]
  have ha₈ : 0 < a ^ 8 := pow_pos (zero_lt_one.trans_le ha) _
  have h₁ : (1 - 4 * τ) * exponent τ m₀ (j + 8) ≤
      (exponent τ m₀ (j + 8) : ℝ) / a ^ 8 := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (eight_lower hτ) (Nat.cast_nonneg _)
  have h₂ : (exponent τ m₀ (j + 8) : ℝ) / a ^ 8 <
      (exponent τ m₀ j : ℝ) + 8 := by
    apply (div_lt_iff₀ ha₈).2
    calc
      _ < a ^ 8 * exponent τ m₀ j + 8 * a ^ 7 := hu
      _ ≤ (exponent τ m₀ j + 8 : ℝ) * a ^ 8 := by
        have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by decide : 7 ≤ 8))
          (by norm_num : (0 : ℝ) ≤ 8)
        rw [add_mul, mul_comm (exponent τ m₀ j : ℝ)]
        exact add_le_add_right hh _
  have h₃ : (exponent τ m₀ j : ℝ) ≤ (exponent τ m₀ (j + 8) : ℝ) / a ^ 8 :=
    (le_div_iff₀ ha₈).2 (by rwa [mul_comm])
  have h₄ : (exponent τ m₀ (j + 8) : ℝ) / a ^ 8 ≤
      (1 - 3.92 * τ) * exponent τ m₀ (j + 8) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (eight_upper hτ hτmax) (Nat.cast_nonneg _)
  simp only [radius, ← Real.rpow_natCast, ← Real.rpow_mul three_pos.le,
    ← Real.rpow_add three_pos]
  exact ⟨three_rpow_mono (by linarith only [h₁, h₂]), three_rpow_mono
    (by simpa only [mul_comm] using h₃.trans h₄)⟩

private theorem compare_nine (hτ : 0 < τ) (hτmax : τ ≤ 1 / 128) (hm : 40 ≤ m₀)
    (n j : ℕ) (hj : j ≤ n) (hjn : n ≤ j + 8) :
    (exponent τ m₀ (n + 1) : ℝ) < 1.33 * exponent τ m₀ j := by
  have hm₀ : 0 < m₀ := by omega
  have hj₄₀ : (40 : ℝ) ≤ exponent τ m₀ j := by
    exact_mod_cast hm.trans (Nat.le_add_right _ _ |>.trans (base_add_le_exponent hτ hm₀ j))
  let i := n + 1 - j
  have hi : 0 < i := by omega
  have hi₉ : i ≤ 9 := by omega
  have hji : j + i = n + 1 := by omega
  have ha : 1 ≤ 1 + τ / 2 := by linarith only [hτ]
  have ha' : 1 + τ / 2 ≤ (257 / 256 : ℝ) := by linarith only [hτmax]
  have hpow k (hk : k ≤ 9) : (1 + τ / 2) ^ k ≤ (1.04 : ℝ) :=
    (pow_le_pow_right₀ ha hk).trans <|
      (pow_le_pow_left₀ (zero_le_one.trans ha) ha' 9).trans (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right (hpow i hi₉)
    (Nat.cast_nonneg (exponent τ m₀ j) : (0 : ℝ) ≤ _)
  have hsum : (i : ℝ) * (1 + τ / 2) ^ (i - 1) ≤ 9 * 1.04 :=
    mul_le_mul (by exact_mod_cast hi₉) (hpow _ (by omega)) (by positivity) (by norm_num)
  have h := (exponent_iterate (m₀ := m₀) hτ.le j i hi).2
  rw [hji] at h
  linarith only [h, hmul, hsum, hj₄₀]

/-- Entrance (a), with the paper's constants and shifted indices. -/
theorem entrance_a (hτ : 0 < τ) (hτmax : τ ≤ 1 / 128) (hm : 40 ≤ m₀) :
    (∀ n, radius τ m₀ n ^ (τ / 2) ≤ scaleRatio τ m₀ n ∧
      scaleRatio τ m₀ n ≤ 3 * radius τ m₀ n ^ (τ / 2)) ∧
    (∀ n : ℕ, 8 ≤ n →
      (3 : ℝ) ^ (-10 : ℝ) * radius τ m₀ n ^ (1 - 4 * τ) ≤ radius τ m₀ (n - 8) ∧
        radius τ m₀ (n - 8) ≤ radius τ m₀ n ^ (1 - 3.92 * τ)) ∧
    (∀ n j : ℕ, j ≤ n → n ≤ j + 8 →
      (exponent τ m₀ (n + 1) : ℝ) < 1.33 * exponent τ m₀ j) := by
  refine ⟨ratio_bounds hτ (by omega), ?_, compare_nine hτ hτmax hm⟩
  intro n hn
  have h := compare_eight (m₀ := m₀) hτ.le hτmax (n - 8)
  rwa [Nat.sub_add_cancel hn] at h

/-- The decaying powers of the radii are dominated by a geometric series. -/
theorem summable_radius_rpow_neg (hτ : 0 < τ) (hm : 0 < m₀) {s : ℝ} (hs : 0 < s) :
    Summable (fun n => radius τ m₀ n ^ (-s)) ∧
      ∑' n, radius τ m₀ n ^ (-s) ≤ (3 : ℝ) ^ (-(m₀ : ℝ) * s) / (1 - (3 : ℝ) ^ (-s)) := by
  let b : ℝ := (3 : ℝ) ^ (-s)
  let c : ℝ := (3 : ℝ) ^ (-(m₀ : ℝ) * s)
  have hb₀ : 0 ≤ b := Real.rpow_nonneg three_pos.le _
  have hb : b < 1 := by
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hs)
  have hgeom : Summable (fun n : ℕ => c * b ^ n) :=
    (summable_geometric_of_lt_one hb₀ hb).mul_left _
  have hdom n : radius τ m₀ n ^ (-s) ≤ c * b ^ n := by
    simp only [radius, b, c, ← Real.rpow_natCast, ← Real.rpow_mul three_pos.le,
      ← Real.rpow_add three_pos]
    have h : (m₀ : ℝ) + n ≤ exponent τ m₀ n := by
      exact_mod_cast base_add_le_exponent hτ hm n
    exact three_rpow_mono (by
      convert mul_le_mul_of_nonpos_right h (neg_nonpos.mpr hs.le) using 1; ring)
  have hsum := Summable.of_nonneg_of_le
    (fun n => Real.rpow_nonneg (pow_nonneg three_pos.le (exponent τ m₀ n)) _) hdom hgeom
  refine ⟨hsum, (hsum.tsum_le_tsum hdom hgeom).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hb₀ hb, div_eq_mul_inv]

end IsotropicDrift.Scales
