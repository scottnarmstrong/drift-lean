/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `p.install`(iv): the arithmetic of the powers of `r`

Section 13, proof of `(iv)`: the bound `r^{.002τ} W_0² (R/T)^{3/2}[r_core/T + r^{-2.05τ} r̂/T]`
for one group, in the form delivered by Minkowski's inequality and the radial estimate:
`(2 (4R/T)^d)^{(2d-1)/(2d)} (A₁ + A₂) C (4R)^{2-d} ≤ 128 C Λ W r^{-2.6395τ}`.
-/

public section

namespace IsotropicDrift.Construction

/-- `ρ^k X^{2-d} = (ρ/X)^k` for `k = d - 2`. -/
theorem instAsm_pow_mul_rpow {d : ℕ} (hd : 3 ≤ d) (ρ : ℝ) {X : ℝ} (hX : 0 < X) :
    ρ ^ (d - 2) * X ^ (2 - (d : ℝ)) = (ρ / X) ^ (d - 2) := by
  rw [div_pow, div_eq_mul_inv]
  congr 1
  rw [show (2 - (d : ℝ)) = -((d - 2 : ℕ) : ℝ) by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring, Real.rpow_neg hX.le, Real.rpow_natCast]

/-- The exponent `d (2d-1)/(2d) = d - 1/2`. -/
theorem instAsm_d_mul_exponent {d : ℕ} (hd : 3 ≤ d) :
    (d : ℝ) * ((2 * (d : ℝ) - 1) / (2 * d)) = d - 1 / 2 := by
  have : (d : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [this]
  field_simp

/-- The power of `u = 4R/T`. -/
theorem instAsm_u_power {d : ℕ} (hd : 3 ≤ d) {r τ u : ℝ} (hr : 1 ≤ r)
    (hr4 : 4 ≤ r ^ (0.12 * τ)) (hu0 : 0 < u) (hu : u ≤ 4 * r ^ (-(0.12 * τ))) :
    (2 * u ^ d) ^ ((2 * (d : ℝ) - 1) / (2 * d)) ≤ 64 * r ^ (-(0.3 * τ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set s : ℝ := (2 * (d : ℝ) - 1) / (2 * d) with hs
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ s := by
    rw [hs]
    apply div_nonneg <;> linarith only [hd3]
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by linarith only [hd3])]
    linarith only [hd3]
  have hq : r ^ (-(0.12 * τ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg hr0.le, one_div]
    exact inv_anti₀ (by norm_num) hr4
  have hu1 : u ≤ 1 := hu.trans (by linarith only [hq])
  have h2 : (2 : ℝ) ^ s ≤ 2 := by
    calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      _ = 2 := Real.rpow_one 2
  have hud : (u ^ d) ^ s = u ^ ((d : ℝ) - 1 / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, instAsm_d_mul_exponent hd]
  have h3 : u ^ ((d : ℝ) - 1 / 2) ≤ u ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith only [hd3])
  have h4 : u ^ ((5 : ℝ) / 2) ≤ (4 * r ^ (-(0.12 * τ))) ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow hu0.le hu (by norm_num)
  have h5 : (4 * r ^ (-(0.12 * τ))) ^ ((5 : ℝ) / 2) ≤ 32 * r ^ (-(0.3 * τ)) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le]
    have h32 : (4 : ℝ) ^ ((5 : ℝ) / 2) = 32 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h32]
    refine le_of_eq (by congr 2; ring)
  have hpos : 0 ≤ u ^ d := pow_nonneg hu0.le _
  calc (2 * u ^ d) ^ s = 2 ^ s * (u ^ d) ^ s := Real.mul_rpow (by norm_num) hpos
    _ ≤ 2 * (32 * r ^ (-(0.3 * τ))) := by
        rw [hud]
        exact mul_le_mul h2 (h3.trans (h4.trans h5)) (Real.rpow_nonneg hu0.le _) zero_le_two
    _ = 64 * r ^ (-(0.3 * τ)) := by ring

/-- The bracket of `p.install`(iv) for one group. -/
theorem instAsm_iv_bracket {d : ℕ} (hd : 3 ≤ d) {r τ T R Λ W H Nc Na ρc ρa : ℝ}
    (hr : 1 ≤ r) (hΛ : 0 ≤ Λ) (hR : r ^ (1 + 0.37 * τ) ≤ R)
    (hρc0 : 0 ≤ ρc) (hρc : ρc ≤ r ^ (1 - 1.97 * τ))
    (hρa0 : 0 ≤ ρa) (hρa : ρa ≤ (1 / 100) * r ^ (-(2.25 * τ)) * T)
    (hT : T ≤ 3 * r ^ (τ / 2) * r) (hH : H ≤ r ^ (0.0005 * τ))
    (hNc0 : 0 ≤ Nc) (hNc : Nc ≤ W) (hNa : Na ≤ W) (hτ : 0 < τ) :
    (Λ * H * Nc * ρc ^ (d - 2) + Λ * r ^ (-(2.05 * τ)) * Na * ρa ^ (d - 2)) *
        (4 * R) ^ (2 - (d : ℝ)) ≤ 2 * Λ * W * r ^ (-(2.3395 * τ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hRlo : 0 < r ^ (1 + 0.37 * τ) := Real.rpow_pos_of_pos hr0 _
  have hR0 : 0 < R := hRlo.trans_le hR
  have h4R : 0 < 4 * R := by positivity
  have hk : d - 2 ≠ 0 := by omega
  have hp (s : ℝ) : 0 ≤ r ^ s := Real.rpow_nonneg hr0.le s
  have hW : 0 ≤ W := hNc0.trans hNc
  -- the two ratios
  have e1 : r ^ (1 - 1.97 * τ) / (4 * r ^ (1 + 0.37 * τ)) = r ^ (-(2.34 * τ)) / 4 := by
    rw [div_mul_eq_div_div_swap, ← Real.rpow_sub hr0]
    congr 2
    ring
  have hq1 : ρc / (4 * R) ≤ r ^ (-(2.34 * τ)) / 4 := by
    rw [← e1]
    exact div_le_div₀ (hρc0.trans hρc) hρc (by positivity) (by linarith only [hR])
  have hq1' : ρc / (4 * R) ≤ r ^ (-(2.34 * τ)) := by
    have := hp (-(2.34 * τ))
    linarith only [hq1, this]
  have hr1 : r ^ (-(2.34 * τ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith only [hτ])
  have hr2 : r ^ (-(2.12 * τ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith only [hτ])
  have hρa' : ρa ≤ (3 / 100) * (r ^ (-(2.25 * τ)) * (r ^ (τ / 2) * r)) := by
    calc ρa ≤ (1 / 100) * r ^ (-(2.25 * τ)) * T := hρa
      _ ≤ (1 / 100) * r ^ (-(2.25 * τ)) * (3 * r ^ (τ / 2) * r) :=
          mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num) (hp _))
      _ = _ := by ring
  have e2 : (3 / 100) * (r ^ (-(2.25 * τ)) * (r ^ (τ / 2) * r)) / (4 * r ^ (1 + 0.37 * τ)) =
      (3 / 400) * r ^ (-(2.12 * τ)) := by
    have : r ^ (-(2.25 * τ)) * (r ^ (τ / 2) * r) = r ^ (-(2.25 * τ) + τ / 2 + 1) := by
      rw [Real.rpow_add hr0, Real.rpow_add hr0, Real.rpow_one]
      ring
    rw [this]
    have : r ^ (-(2.25 * τ) + τ / 2 + 1) / r ^ (1 + 0.37 * τ) = r ^ (-(2.12 * τ)) := by
      rw [← Real.rpow_sub hr0]
      congr 1
      ring
    calc (3 / 100) * r ^ (-(2.25 * τ) + τ / 2 + 1) / (4 * r ^ (1 + 0.37 * τ))
        = (3 / 400) * (r ^ (-(2.25 * τ) + τ / 2 + 1) / r ^ (1 + 0.37 * τ)) := by
          field_simp
          ring
      _ = _ := by rw [this]
  have hq2 : ρa / (4 * R) ≤ (3 / 400) * r ^ (-(2.12 * τ)) := by
    rw [← e2]
    exact div_le_div₀ (by positivity) hρa' (by positivity) (by linarith only [hR])
  have hq2' : ρa / (4 * R) ≤ r ^ (-(2.12 * τ)) := by
    have := hp (-(2.12 * τ))
    linarith only [hq2, this]
  have hq2'' : ρa / (4 * R) ≤ 1 := hq2'.trans hr2
  have hq1'' : ρc / (4 * R) ≤ 1 := hq1'.trans hr1
  have hpc : (ρc / (4 * R)) ^ (d - 2) ≤ r ^ (-(2.34 * τ)) :=
    (pow_le_of_le_one (by positivity) hq1'' hk).trans hq1'
  have hpa : (ρa / (4 * R)) ^ (d - 2) ≤ r ^ (-(2.12 * τ)) :=
    (pow_le_of_le_one (by positivity) hq2'' hk).trans hq2'
  rw [add_mul]
  have t1 : Λ * H * Nc * ρc ^ (d - 2) * (4 * R) ^ (2 - (d : ℝ)) ≤
      Λ * W * r ^ (-(2.3395 * τ)) := by
    have e : Λ * H * Nc * ρc ^ (d - 2) * (4 * R) ^ (2 - (d : ℝ)) =
        Λ * H * Nc * (ρc / (4 * R)) ^ (d - 2) := by
      rw [mul_assoc (Λ * H * Nc) _ _, instAsm_pow_mul_rpow hd ρc h4R]
    rw [e]
    have hs1 : r ^ (0.0005 * τ) * r ^ (-(2.34 * τ)) ≤ r ^ (-(2.3395 * τ)) := by
      rw [← Real.rpow_add hr0]
      exact le_of_eq (by congr 1; ring)
    calc Λ * H * Nc * (ρc / (4 * R)) ^ (d - 2)
        ≤ Λ * r ^ (0.0005 * τ) * W * r ^ (-(2.34 * τ)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hH hΛ) hNc hNc0
            (mul_nonneg hΛ (hp _))) hpc (by positivity) (mul_nonneg (mul_nonneg hΛ (hp _)) hW)
      _ = Λ * W * (r ^ (0.0005 * τ) * r ^ (-(2.34 * τ))) := by ring
      _ ≤ Λ * W * r ^ (-(2.3395 * τ)) := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hΛ hW)
  have t2 : Λ * r ^ (-(2.05 * τ)) * Na * ρa ^ (d - 2) * (4 * R) ^ (2 - (d : ℝ)) ≤
      Λ * W * r ^ (-(2.3395 * τ)) := by
    have e : Λ * r ^ (-(2.05 * τ)) * Na * ρa ^ (d - 2) * (4 * R) ^ (2 - (d : ℝ)) =
        Λ * r ^ (-(2.05 * τ)) * Na * (ρa / (4 * R)) ^ (d - 2) := by
      rw [mul_assoc (Λ * r ^ (-(2.05 * τ)) * Na) _ _, instAsm_pow_mul_rpow hd ρa h4R]
    rw [e]
    have hs2 : r ^ (-(2.05 * τ)) * r ^ (-(2.12 * τ)) ≤ r ^ (-(2.3395 * τ)) := by
      rw [← Real.rpow_add hr0]
      exact Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hτ])
    calc Λ * r ^ (-(2.05 * τ)) * Na * (ρa / (4 * R)) ^ (d - 2)
        ≤ Λ * r ^ (-(2.05 * τ)) * W * r ^ (-(2.12 * τ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hNa (mul_nonneg hΛ (hp _))) hpa (by positivity)
            (mul_nonneg (mul_nonneg hΛ (hp _)) hW)
      _ = Λ * W * (r ^ (-(2.05 * τ)) * r ^ (-(2.12 * τ))) := by ring
      _ ≤ Λ * W * r ^ (-(2.3395 * τ)) := mul_le_mul_of_nonneg_left hs2 (mul_nonneg hΛ hW)
  linarith only [t1, t2]

/-- One group, all factors: `(2 (4R/T)^d)^s (A₁ + A₂) C (4R)^{2-d} ≤ 128 C Λ W r^{-2.6395τ}`. -/
theorem instAsm_iv_group {d : ℕ} (hd : 3 ≤ d) {r τ T R Λ W H Nc Na ρc ρa Crad : ℝ}
    (hr : 1 ≤ r) (hτ : 0 < τ) (hr4 : 4 ≤ r ^ (0.12 * τ)) (hΛ : 0 ≤ Λ) (hC : 0 ≤ Crad)
    (hT0 : 0 < T) (hR : r ^ (1 + 0.37 * τ) ≤ R) (hRT : R ≤ r ^ (-(0.12 * τ)) * T)
    (hρc0 : 0 ≤ ρc) (hρc : ρc ≤ r ^ (1 - 1.97 * τ))
    (hρa0 : 0 ≤ ρa) (hρa : ρa ≤ (1 / 100) * r ^ (-(2.25 * τ)) * T)
    (hT : T ≤ 3 * r ^ (τ / 2) * r) (hH0 : 0 ≤ H) (hH : H ≤ r ^ (0.0005 * τ))
    (hNc0 : 0 ≤ Nc) (hNc : Nc ≤ W) (hNa0 : 0 ≤ Na) (hNa : Na ≤ W) :
    (2 * ((4 * R) ^ d / T ^ d)) ^ ((2 * (d : ℝ) - 1) / (2 * d)) *
        ((Λ * H * Nc * ρc ^ (d - 2) + Λ * r ^ (-(2.05 * τ)) * Na * ρa ^ (d - 2)) *
          (Crad * (4 * R) ^ (2 - (d : ℝ)))) ≤
      128 * Crad * Λ * W * r ^ (-(2.6395 * τ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hRlo : 0 < r ^ (1 + 0.37 * τ) := Real.rpow_pos_of_pos hr0 _
  have hR0 : 0 < R := hRlo.trans_le hR
  have hu0 : 0 < 4 * R / T := by positivity
  have hu : 4 * R / T ≤ 4 * r ^ (-(0.12 * τ)) := by
    rw [div_le_iff₀ hT0]
    nlinarith only [hRT]
  have e : (4 * R) ^ d / T ^ d = (4 * R / T) ^ d := (div_pow _ _ _).symm
  rw [e]
  have h1 := instAsm_u_power hd hr hr4 hu0 hu
  have h2 := instAsm_iv_bracket hd hr hΛ hR hρc0 hρc hρa0 hρa hT hH hNc0 hNc hNa hτ
  have hW : 0 ≤ W := hNc0.trans hNc
  have hb : 0 ≤ (Λ * H * Nc * ρc ^ (d - 2) + Λ * r ^ (-(2.05 * τ)) * Na * ρa ^ (d - 2)) *
      (4 * R) ^ (2 - (d : ℝ)) := by positivity
  have hp (s : ℝ) : 0 ≤ r ^ s := Real.rpow_nonneg hr0.le s
  calc (2 * (4 * R / T) ^ d) ^ ((2 * (d : ℝ) - 1) / (2 * d)) *
        ((Λ * H * Nc * ρc ^ (d - 2) + Λ * r ^ (-(2.05 * τ)) * Na * ρa ^ (d - 2)) *
          (Crad * (4 * R) ^ (2 - (d : ℝ))))
      = Crad * ((2 * (4 * R / T) ^ d) ^ ((2 * (d : ℝ) - 1) / (2 * d)) *
        ((Λ * H * Nc * ρc ^ (d - 2) + Λ * r ^ (-(2.05 * τ)) * Na * ρa ^ (d - 2)) *
          (4 * R) ^ (2 - (d : ℝ)))) := by ring
    _ ≤ Crad * ((64 * r ^ (-(0.3 * τ))) * (2 * Λ * W * r ^ (-(2.3395 * τ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hb (by positivity)) hC
    _ = 128 * Crad * Λ * W * (r ^ (-(0.3 * τ)) * r ^ (-(2.3395 * τ))) := by ring
    _ = 128 * Crad * Λ * W * r ^ (-(2.6395 * τ)) := by
        rw [← Real.rpow_add hr0]
        congr 2
        ring

/-- The smallness `9^d M (2ρ)^d ≤ T^d/2` of the removed part of the cube (Section 13, proof of
`(iv)`, first sentence). -/
theorem instAsm_hsmall {d : ℕ} (hd : 3 ≤ d) {r τ T W Cc M ρ : ℝ} (hr : 1 ≤ r) (hτ : 0 < τ)
    (hT0 : 0 < T) (hWc : W ≤ Cc * Real.log r) (hM0 : 0 ≤ M) (hM : M ≤ 10 ^ d * W)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (1 / 100) * r ^ (-(2.25 * τ)) * T)
    (hscale : 2 * (9 / 5 : ℝ) ^ d * |Cc| * (1 + Real.log r) ^ 3 ≤ r ^ (2.25 * τ)) :
    ((9 : ℝ) ^ d * M) * (2 * ρ) ^ d ≤ T ^ d / 2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  set x : ℝ := r ^ (-(2.25 * τ)) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hr0 _
  have hx1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith only [hτ])
  have hdx : x ^ d ≤ x := pow_le_of_le_one hx0.le hx1 (by omega)
  have hxinv : x * r ^ (2.25 * τ) = 1 := by
    rw [hx, ← Real.rpow_add hr0]
    simp
  have h2ρ : 2 * ρ ≤ (1 / 50) * x * T := by linarith only [hρ]
  have hpow : (2 * ρ) ^ d ≤ ((1 / 50 : ℝ) * x * T) ^ d :=
    pow_le_pow_left₀ (by linarith only [hρ0]) h2ρ d
  have hW0 : 0 ≤ W := by
    by_contra h
    push Not at h
    have : M ≤ 10 ^ d * W := hM
    nlinarith only [this, hM0, h, pow_pos (show (0 : ℝ) < 10 by norm_num) d]
  have hlogle : Real.log r ≤ (1 + Real.log r) ^ 3 := by
    have h1 : 1 ≤ 1 + Real.log r := by linarith only [hlog]
    calc Real.log r ≤ 1 + Real.log r := by linarith only
      _ ≤ (1 + Real.log r) ^ 3 := le_self_pow₀ h1 (by norm_num)
  have hmain : ((9 : ℝ) ^ d * M) * (2 * ρ) ^ d ≤
      (9 / 5 : ℝ) ^ d * W * x * T ^ d := by
    calc ((9 : ℝ) ^ d * M) * (2 * ρ) ^ d
        ≤ ((9 : ℝ) ^ d * (10 ^ d * W)) * (((1 / 50 : ℝ) * x * T) ^ d) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM (by positivity)) hpow (by positivity)
            (by positivity)
      _ = (9 / 5 : ℝ) ^ d * W * x ^ d * T ^ d := by
          rw [mul_pow, mul_pow, show (9 / 5 : ℝ) = 9 * 10 * (1 / 50) by norm_num, mul_pow, mul_pow]
          ring
      _ ≤ (9 / 5 : ℝ) ^ d * W * x * T ^ d := by
          have : 0 ≤ (9 / 5 : ℝ) ^ d * W * T ^ d := by positivity
          nlinarith only [hdx, this]
  refine hmain.trans ?_
  have hCc : W ≤ |Cc| * Real.log r :=
    hWc.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hlog)
  have h3 : (9 / 5 : ℝ) ^ d * W * x ≤ 1 / 2 := by
    have h4 : 2 * (9 / 5 : ℝ) ^ d * W ≤ r ^ (2.25 * τ) := by
      calc 2 * (9 / 5 : ℝ) ^ d * W ≤ 2 * (9 / 5 : ℝ) ^ d * (|Cc| * Real.log r) :=
            mul_le_mul_of_nonneg_left hCc (by positivity)
        _ ≤ 2 * (9 / 5 : ℝ) ^ d * (|Cc| * (1 + Real.log r) ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogle (abs_nonneg _))
              (by positivity)
        _ = 2 * (9 / 5 : ℝ) ^ d * |Cc| * (1 + Real.log r) ^ 3 := by ring
        _ ≤ _ := hscale
    nlinarith only [h4, hx0, hxinv]
  calc (9 / 5 : ℝ) ^ d * W * x * T ^ d ≤ (1 / 2) * T ^ d :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = T ^ d / 2 := by ring

end IsotropicDrift.Construction

end
