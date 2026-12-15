/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The real-number inequalities of the clean-cell estimate

Pure inequalities between powers of `3`, for the exponents `a = m_{n-2}`, `b = m_{n-1}`,
`c = m_n` with `(1 + t/2) a ≤ b ≤ (1 + t/2) a + 1` and `(1 + t/2) b ≤ c ≤ (1 + t/2) b + 1`, in the
regime `t a ≥ 8`.  They give the size conditions of `t.constitutive` and the bound
`κ' ≤ r^{-0.22 τ}` of Section 11 (`h = 3^a`, `H = 3^b`, `r = 3^c`).
-/

public section

namespace IsotropicDrift.UpdateCleanCell

/-- The data of the exponent inequalities. -/
structure ExpData (t a b c : ℝ) : Prop where
  t_pos : 0 < t
  t_le : t ≤ 1 / 16
  a_big : 8 ≤ t * a
  b_ge : (1 + t / 2) * a ≤ b
  b_le : b ≤ (1 + t / 2) * a + 1
  c_ge : (1 + t / 2) * b ≤ c
  c_le : c ≤ (1 + t / 2) * b + 1

namespace ExpData

variable {t a b c : ℝ}

theorem a_ge (h : ExpData t a b c) : 128 ≤ a := by
  have := h.a_big
  have ht := h.t_pos
  have ht1 := h.t_le
  by_contra hlt
  have hlt' := not_le.mp hlt
  nlinarith only [this, ht, ht1, hlt']

theorem a_pos (h : ExpData t a b c) : 0 < a := by linarith only [h.a_ge]

theorem b_ge_a4 (h : ExpData t a b c) : a + 4 ≤ b := by
  nlinarith only [h.b_ge, h.a_big]

theorem a_le_b (h : ExpData t a b c) : a ≤ b := by linarith only [h.b_ge_a4]

theorem b_le_c (h : ExpData t a b c) : b ≤ c := by
  have := h.t_pos
  nlinarith only [h.c_ge, h.b_ge, h.a_ge, this, h.a_le_b]

/-- `c ≤ 1.064 a + 2.04`. -/
theorem c_le' (h : ExpData t a b c) : c ≤ 1.064 * a + 2.04 := by
  have ht := h.t_pos
  have ht1 := h.t_le
  have ha := h.a_pos
  have h1 : (1 + t / 2) * b ≤ (1 + t / 2) * ((1 + t / 2) * a + 1) :=
    mul_le_mul_of_nonneg_left h.b_le (by positivity)
  have h2 : (1 + t / 2) * ((1 + t / 2) * a + 1) ≤ 1.064 * a + 1.04 := by
    nlinarith only [ht, ht1, ha, mul_nonneg ht.le ha.le]
  linarith only [h.c_le, h1, h2]

end ExpData

section Powers

variable {t a b c : ℝ}

private theorem three_rpow_le {x y : ℝ} (h : x ≤ y) : (3 : ℝ) ^ x ≤ (3 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem three_rpow_pos (x : ℝ) : 0 < (3 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x

/-- `40 h ≤ H`. -/
theorem forty_mul_le (h : ExpData t a b c) : 40 * (3 : ℝ) ^ a ≤ (3 : ℝ) ^ b := by
  have h1 : (3 : ℝ) ^ (a + 4) ≤ (3 : ℝ) ^ b := three_rpow_le h.b_ge_a4
  have h2 : (3 : ℝ) ^ (a + 4) = (3 : ℝ) ^ a * 81 := by
    rw [Real.rpow_add (by norm_num)]
    norm_num
  nlinarith only [h1, h2, three_rpow_pos a]

private theorem rpow3_rpow (x y : ℝ) : ((3 : ℝ) ^ x) ^ y = (3 : ℝ) ^ (x * y) :=
  (Real.rpow_mul (by norm_num) x y).symm

/-- `r^δ ≥ 2` when `δ a ≥ 1`. -/
theorem two_le_rpow (h : ExpData t a b c) {δ : ℝ} (hδ : 1 ≤ δ * a) (hδ0 : 0 ≤ δ) :
    2 ≤ ((3 : ℝ) ^ c) ^ δ := by
  rw [rpow3_rpow]
  have h1 : (3 : ℝ) ^ (1 : ℝ) ≤ (3 : ℝ) ^ (c * δ) := by
    refine three_rpow_le ?_
    nlinarith only [hδ, h.b_le_c, h.a_le_b, hδ0]
  rw [Real.rpow_one] at h1
  linarith only [h1]

/-- The labels of the hierarchy are small compared with `h`: `22 · 3 H^{1 - 1.75 t} < h`. -/
theorem radius_small (h : ExpData t a b c) :
    22 * (3 * ((3 : ℝ) ^ b) ^ (1 - 1.75 * t)) < (3 : ℝ) ^ a := by
  rw [rpow3_rpow]
  have ht := h.t_pos
  have hexp : b * (1 - 1.75 * t) ≤ a - 1.25 * t * a + 1 := by
    nlinarith only [h.b_le, h.a_pos, ht, h.t_le, mul_nonneg ht.le h.a_pos.le,
      mul_nonneg (mul_nonneg ht.le ht.le) h.a_pos.le]
  have h1 : (3 : ℝ) ^ (b * (1 - 1.75 * t)) ≤ (3 : ℝ) ^ (a - 4) := by
    refine three_rpow_le ?_
    nlinarith only [hexp, h.a_big]
  have h2 : (3 : ℝ) ^ (a - 4) = (3 : ℝ) ^ a / 81 := by
    rw [Real.rpow_sub (by norm_num)]
    norm_num
  have := three_rpow_pos a
  rw [h2] at h1
  nlinarith only [h1, this]

/-- `(1 + u)/h ≤ 3^{3 - 1.25 t a}` for `u ≤ 3 H^{1 - 1.75 t}`. -/
theorem ratio_le (h : ExpData t a b c) {u : ℝ}
    (hu : u ≤ 3 * ((3 : ℝ) ^ b) ^ (1 - 1.75 * t)) :
    (1 + u) / (3 : ℝ) ^ a ≤ (3 : ℝ) ^ (3 - 1.25 * t * a) := by
  rw [rpow3_rpow] at hu
  have ht := h.t_pos
  have hexp : b * (1 - 1.75 * t) ≤ a - 1.25 * t * a + 1 := by
    nlinarith only [h.b_le, h.a_pos, ht, h.t_le, mul_nonneg ht.le h.a_pos.le,
      mul_nonneg (mul_nonneg ht.le ht.le) h.a_pos.le]
  have hnn : 0 ≤ b * (1 - 1.75 * t) := by
    have := h.a_le_b
    have := h.a_pos
    nlinarith only [h.t_le, this, h.a_le_b]
  have hX1 : 1 ≤ (3 : ℝ) ^ (b * (1 - 1.75 * t)) := Real.one_le_rpow (by norm_num) hnn
  have hX2 : (3 : ℝ) ^ (b * (1 - 1.75 * t)) ≤ 3 * (3 : ℝ) ^ (a - 1.25 * t * a) := by
    have h1 : (3 : ℝ) ^ (b * (1 - 1.75 * t)) ≤ (3 : ℝ) ^ ((a - 1.25 * t * a) + 1) :=
      three_rpow_le hexp
    rw [Real.rpow_add (by norm_num), Real.rpow_one] at h1
    linarith only [h1]
  have hY : 1 + u ≤ (3 : ℝ) ^ (3 - 1.25 * t * a) * (3 : ℝ) ^ a := by
    rw [← Real.rpow_add (by norm_num)]
    have h3 : (3 : ℝ) ^ (3 - 1.25 * t * a + a) = 27 * (3 : ℝ) ^ (a - 1.25 * t * a) := by
      have : 3 - 1.25 * t * a + a = (a - 1.25 * t * a) + (3 : ℕ) := by push_cast; ring
      rw [this, Real.rpow_add (by norm_num), Real.rpow_natCast]
      norm_num
      ring
    rw [h3]
    have := three_rpow_pos (a - 1.25 * t * a)
    nlinarith only [hX1, hX2, hu, this]
  rw [div_le_iff₀ (three_rpow_pos a)]
  exact hY

/-- The factor `θ` of `t.constitutive` is at most `r^{-0.23 τ}`. -/
theorem theta_le (h : ExpData t a b c) {δ u : ℝ} (hδ0 : 0 < δ) (hδt : δ ≤ t / 200)
    (hu0 : 0 ≤ u) (hu : u ≤ 3 * ((3 : ℝ) ^ b) ^ (1 - 1.75 * t)) :
    (((3 : ℝ) ^ c) ^ (-δ)) ^ (-(1 / 2 : ℝ)) * ((1 + u) / (3 : ℝ) ^ a) ^ (1 / 2 : ℝ) ≤
      ((3 : ℝ) ^ c) ^ (-(0.23 * t)) := by
  have hY := ratio_le h hu
  have hY0 : 0 ≤ (1 + u) / (3 : ℝ) ^ a := div_nonneg (by linarith only [hu0]) (three_rpow_pos a).le
  have h1 : ((1 + u) / (3 : ℝ) ^ a) ^ (1 / 2 : ℝ) ≤ ((3 : ℝ) ^ (3 - 1.25 * t * a)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hY0 hY (by norm_num)
  rw [rpow3_rpow] at h1
  rw [rpow3_rpow, rpow3_rpow, rpow3_rpow]
  have h2 : (3 : ℝ) ^ (c * -δ * -(1 / 2 : ℝ)) * ((1 + u) / (3 : ℝ) ^ a) ^ (1 / 2 : ℝ) ≤
      (3 : ℝ) ^ (c * -δ * -(1 / 2 : ℝ)) * (3 : ℝ) ^ ((3 - 1.25 * t * a) * (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left h1 (three_rpow_pos _).le
  refine h2.trans ?_
  rw [← Real.rpow_add (by norm_num)]
  refine three_rpow_le ?_
  have hc := h.c_le'
  have ht := h.t_pos
  have hab := h.a_pos
  have hc0 : 0 ≤ c := by linarith only [h.b_le_c, h.a_le_b, hab]
  nlinarith only [hc, ht, h.t_le, hδt, hδ0, h.a_big, hc0, mul_nonneg ht.le hc0,
    mul_nonneg hδ0.le hc0, mul_nonneg ht.le hab.le, mul_le_mul_of_nonneg_right hδt hc0]

/-- `(h/H)^{1/2} ≤ r^{-0.23 τ}`. -/
theorem sqrt_ratio_le (h : ExpData t a b c) :
    ((3 : ℝ) ^ a / (3 : ℝ) ^ b) ^ (1 / 2 : ℝ) ≤ ((3 : ℝ) ^ c) ^ (-(0.23 * t)) := by
  rw [← Real.rpow_sub (by norm_num), rpow3_rpow, rpow3_rpow]
  refine three_rpow_le ?_
  have hc := h.c_le'
  have ht := h.t_pos
  nlinarith only [hc, ht, h.t_le, h.a_big, h.b_ge, h.a_ge, mul_nonneg ht.le h.a_pos.le]

/-- `(14 · h^{-t}/10⁴)^{1/2} ≤ r^{-0.23 τ}`. -/
theorem sqrt_eps_le (h : ExpData t a b c) :
    Real.sqrt (14 * (((3 : ℝ) ^ a) ^ (-t) / 10 ^ 4)) ≤ ((3 : ℝ) ^ c) ^ (-(0.23 * t)) := by
  rw [Real.sqrt_eq_rpow]
  have h0 : 14 * (((3 : ℝ) ^ a) ^ (-t) / 10 ^ 4) ≤ ((3 : ℝ) ^ a) ^ (-t) := by
    have := Real.rpow_nonneg (three_rpow_pos a).le (-t)
    nlinarith only [this]
  have h1 : (14 * (((3 : ℝ) ^ a) ^ (-t) / 10 ^ 4)) ^ (1 / 2 : ℝ) ≤
      (((3 : ℝ) ^ a) ^ (-t)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by have := Real.rpow_nonneg (three_rpow_pos a).le (-t); positivity) h0
      (by norm_num)
  refine h1.trans ?_
  rw [rpow3_rpow, rpow3_rpow, rpow3_rpow]
  refine three_rpow_le ?_
  have hc := h.c_le'
  have ht := h.t_pos
  nlinarith only [hc, ht, h.t_le, h.a_big, h.a_ge, mul_nonneg ht.le h.a_pos.le]

/-- The final bound: `C_d^{n+1} (e_*^{1/2} + θ + (h/H)^{1/2}) ≤ r^{-0.22 τ}` once
`3 C_d^{n+1} ≤ r^{0.01 τ}` (Section 11). -/
theorem kappa_le (h : ExpData t a b c) {θ Dn : ℝ} (hθ : θ ≤ ((3 : ℝ) ^ c) ^ (-(0.23 * t)))
    (hD0 : 0 ≤ Dn) (hD : 3 * Dn ≤ ((3 : ℝ) ^ c) ^ (0.01 * t)) :
    Dn * (Real.sqrt (14 * (((3 : ℝ) ^ a) ^ (-t) / 10 ^ 4)) + θ +
        ((3 : ℝ) ^ a / (3 : ℝ) ^ b) ^ (1 / 2 : ℝ)) ≤ ((3 : ℝ) ^ c) ^ (-(0.22 * t)) := by
  have h1 := sqrt_eps_le h
  have h3 := sqrt_ratio_le h
  have hR0 : 0 ≤ ((3 : ℝ) ^ c) ^ (-(0.23 * t)) := Real.rpow_nonneg (three_rpow_pos c).le _
  have hsum : Real.sqrt (14 * (((3 : ℝ) ^ a) ^ (-t) / 10 ^ 4)) + θ +
      ((3 : ℝ) ^ a / (3 : ℝ) ^ b) ^ (1 / 2 : ℝ) ≤ 3 * ((3 : ℝ) ^ c) ^ (-(0.23 * t)) := by
    linarith only [h1, hθ, h3]
  have hmul : ((3 : ℝ) ^ c) ^ (0.01 * t) * ((3 : ℝ) ^ c) ^ (-(0.23 * t)) =
      ((3 : ℝ) ^ c) ^ (-(0.22 * t)) := by
    rw [← Real.rpow_add (three_rpow_pos c)]
    congr 1
    ring
  rw [← hmul]
  calc Dn * (Real.sqrt (14 * (((3 : ℝ) ^ a) ^ (-t) / 10 ^ 4)) + θ +
        ((3 : ℝ) ^ a / (3 : ℝ) ^ b) ^ (1 / 2 : ℝ))
      ≤ Dn * (3 * ((3 : ℝ) ^ c) ^ (-(0.23 * t))) := mul_le_mul_of_nonneg_left hsum hD0
    _ = (3 * Dn) * ((3 : ℝ) ^ c) ^ (-(0.23 * t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hD hR0

end Powers

end IsotropicDrift.UpdateCleanCell

end
