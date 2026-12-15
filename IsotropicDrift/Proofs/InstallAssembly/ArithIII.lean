/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `p.install`(iii): the arithmetic of the powers of `r`

Section 13, proof of `(iii)`: with `ρ_core ≤ r^{1-1.97τ}`, `4 r̂ ≤ r^{-2.25τ}T/100`,
`R_rep ≥ r^{1+.37τ}`, `H₀^{W₀} ≤ r^{.0005τ}`, the profile is at most `C W₀ r^{-2.34τ}` where
`|x - x_γ| ≥ 1.26 R_rep`, and `T (.21 R_rep)^{-1} ≤ C r^{.13τ}`.
-/

public section

namespace IsotropicDrift.Construction

/-- `x / R ≤ Y / Rlo` for `0 ≤ x ≤ Y`, `0 < Rlo ≤ R`. -/
theorem instAsm_div_le_div {x Y R Rlo : ℝ} (hx : 0 ≤ x) (hxY : x ≤ Y) (hRlo : 0 < Rlo)
    (hR : Rlo ≤ R) : x / R ≤ Y / Rlo :=
  div_le_div₀ (hx.trans hxY) hxY hRlo hR

/-- The profile at a point at distance `≥ 1.26 R` from the group, in powers of `r`. -/
theorem instAsm_profile_far_arith {r τ T R ρc ρa H Nc Na W : ℝ}
    (hr : 1 ≤ r) (hτ : 0 < τ) (hR : r ^ (1 + 0.37 * τ) ≤ R)
    (hρc0 : 0 ≤ ρc) (hρc : ρc ≤ r ^ (1 - 1.97 * τ))
    (hρa0 : 0 ≤ ρa) (hρa : ρa ≤ (1 / 100) * r ^ (-(2.25 * τ)) * T)
    (hT : T ≤ 3 * r ^ (τ / 2) * r)
    (hH : H ≤ r ^ (0.0005 * τ)) (hNc : 0 ≤ Nc) (hNcW : Nc ≤ W) (hNaW : Na ≤ W) :
    H * (Nc * (ρc / (0.26 * R))) + r ^ (-(2.05 * τ)) * (Na * (ρa / (0.26 * R))) ≤
      5 * W * r ^ (-(2.3395 * τ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hRlo : 0 < r ^ (1 + 0.37 * τ) := Real.rpow_pos_of_pos hr0 _
  have hR0 : 0 < R := hRlo.trans_le hR
  have hW : 0 ≤ W := hNc.trans hNcW
  have hp (s : ℝ) : 0 ≤ r ^ s := Real.rpow_nonneg hr0.le s
  -- the core term
  have e1 : r ^ (1 - 1.97 * τ) / r ^ (1 + 0.37 * τ) = r ^ (-(2.34 * τ)) := by
    rw [← Real.rpow_sub hr0]
    congr 1
    ring
  have hc : ρc / (0.26 * R) ≤ r ^ (-(2.34 * τ)) / 0.26 := by
    have h := instAsm_div_le_div hρc0 hρc hRlo hR
    rw [e1] at h
    have e : ρc / (0.26 * R) = (ρc / R) / 0.26 := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right h (by norm_num)
  -- the candidate term
  have e2 : r ^ (-(2.25 * τ)) * (3 * r ^ (τ / 2) * r) / r ^ (1 + 0.37 * τ) =
      3 * r ^ (-(2.12 * τ)) := by
    have : r ^ (-(2.25 * τ)) * (3 * r ^ (τ / 2) * r) =
        3 * r ^ (-(2.25 * τ) + τ / 2 + 1) := by
      rw [Real.rpow_add hr0, Real.rpow_add hr0, Real.rpow_one]
      ring
    rw [this, mul_div_assoc, ← Real.rpow_sub hr0]
    congr 2
    ring
  have hρa' : ρa ≤ (1 / 100) * (r ^ (-(2.25 * τ)) * (3 * r ^ (τ / 2) * r)) :=
    hρa.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (hp _)) (by norm_num))
  have ha : ρa / (0.26 * R) ≤ (3 / 100) * r ^ (-(2.12 * τ)) / 0.26 := by
    have h := instAsm_div_le_div hρa0 hρa' hRlo hR
    have e : (1 / 100) * (r ^ (-(2.25 * τ)) * (3 * r ^ (τ / 2) * r)) / r ^ (1 + 0.37 * τ) =
        (3 / 100) * r ^ (-(2.12 * τ)) := by
      rw [mul_div_assoc, e2]
      ring
    rw [e] at h
    have e' : ρa / (0.26 * R) = (ρa / R) / 0.26 := by field_simp
    rw [e']
    exact div_le_div_of_nonneg_right h (by norm_num)
  -- combine
  have hs1 : r ^ (0.0005 * τ) * r ^ (-(2.34 * τ)) ≤ r ^ (-(2.3395 * τ)) := by
    rw [← Real.rpow_add hr0]
    exact le_of_eq (by congr 1; ring)
  have hs2 : r ^ (-(2.05 * τ)) * r ^ (-(2.12 * τ)) ≤ r ^ (-(2.3395 * τ)) := by
    rw [← Real.rpow_add hr0]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hτ])
  have t1 : H * (Nc * (ρc / (0.26 * R))) ≤ r ^ (0.0005 * τ) * (W * (r ^ (-(2.34 * τ)) / 0.26)) := by
    have hq : 0 ≤ ρc / (0.26 * R) := by positivity
    exact mul_le_mul hH (mul_le_mul hNcW hc hq hW) (mul_nonneg hNc hq) (hp _)
  have t2 : r ^ (-(2.05 * τ)) * (Na * (ρa / (0.26 * R))) ≤
      r ^ (-(2.05 * τ)) * (W * ((3 / 100) * r ^ (-(2.12 * τ)) / 0.26)) := by
    have hq : 0 ≤ ρa / (0.26 * R) := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul hNaW ha hq hW) (hp _)
  have hW1 : r ^ (0.0005 * τ) * (W * (r ^ (-(2.34 * τ)) / 0.26)) =
      (W / 0.26) * (r ^ (0.0005 * τ) * r ^ (-(2.34 * τ))) := by ring
  have hW2 : r ^ (-(2.05 * τ)) * (W * ((3 / 100) * r ^ (-(2.12 * τ)) / 0.26)) =
      (3 / 100) * (W / 0.26) * (r ^ (-(2.05 * τ)) * r ^ (-(2.12 * τ))) := by ring
  rw [hW1] at t1
  rw [hW2] at t2
  have hW26 : 0 ≤ W / 0.26 := by positivity
  have u1 : (W / 0.26) * (r ^ (0.0005 * τ) * r ^ (-(2.34 * τ))) ≤
      (W / 0.26) * r ^ (-(2.3395 * τ)) := mul_le_mul_of_nonneg_left hs1 hW26
  have u2 : (3 / 100) * (W / 0.26) * (r ^ (-(2.05 * τ)) * r ^ (-(2.12 * τ))) ≤
      (3 / 100) * (W / 0.26) * r ^ (-(2.3395 * τ)) :=
    mul_le_mul_of_nonneg_left hs2 (by positivity)
  have hfin : (W / 0.26) * r ^ (-(2.3395 * τ)) + (3 / 100) * (W / 0.26) * r ^ (-(2.3395 * τ)) ≤
      5 * W * r ^ (-(2.3395 * τ)) := by
    have hq := hp (-(2.3395 * τ))
    have : (W / 0.26) + (3 / 100) * (W / 0.26) ≤ 5 * W := by
      have : W / 0.26 + 3 / 100 * (W / 0.26) = W * (1.03 / 0.26) := by ring
      rw [this]
      nlinarith only [hW]
    nlinarith only [this, hq, mul_le_mul_of_nonneg_right this hq]
  linarith only [t1, t2, u1, u2, hfin]

/-- The final power count of `p.install`(iii). -/
theorem instAsm_iii_final {r τ T Λ W : ℝ} (hr : 1 ≤ r)
    (hT : T ≤ 3 * r ^ (τ / 2) * r) (hΛ : 0 ≤ Λ) (hW : 0 ≤ W)
    (hab : 143 * (Λ * W) ≤ r ^ (0.0195 * τ)) :
    T * (2 * (Λ * (5 * W * r ^ (-(2.3395 * τ)))) * (0.21 * r ^ (1 + 0.37 * τ))⁻¹) ≤
      r ^ (-(2.19 * τ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp (s : ℝ) : 0 < r ^ s := Real.rpow_pos_of_pos hr0 s
  have hQ : 0 ≤ (0.21 * r ^ (1 + 0.37 * τ))⁻¹ := by
    have := hp (1 + 0.37 * τ)
    positivity
  have h1 : T * (2 * (Λ * (5 * W * r ^ (-(2.3395 * τ)))) * (0.21 * r ^ (1 + 0.37 * τ))⁻¹) ≤
      (3 * r ^ (τ / 2) * r) * (2 * (Λ * (5 * W * r ^ (-(2.3395 * τ)))) *
        (0.21 * r ^ (1 + 0.37 * τ))⁻¹) := by
    refine mul_le_mul_of_nonneg_right hT (mul_nonneg (mul_nonneg zero_le_two
      (mul_nonneg hΛ (mul_nonneg (mul_nonneg (by norm_num) hW) (hp _).le))) hQ)
  refine h1.trans ?_
  have e : (3 * r ^ (τ / 2) * r) * (2 * (Λ * (5 * W * r ^ (-(2.3395 * τ)))) *
        (0.21 * r ^ (1 + 0.37 * τ))⁻¹) =
      (30 / 0.21) * (Λ * W) * (r ^ (τ / 2) * r ^ (-(2.3395 * τ)) * r / r ^ (1 + 0.37 * τ)) := by
    field_simp
    ring
  have e2 : r ^ (τ / 2) * r ^ (-(2.3395 * τ)) * r / r ^ (1 + 0.37 * τ) = r ^ (-(2.2095 * τ)) := by
    have : r ^ (τ / 2) * r ^ (-(2.3395 * τ)) * r = r ^ (τ / 2 + -(2.3395 * τ) + 1) := by
      rw [Real.rpow_add hr0, Real.rpow_add hr0, Real.rpow_one]
    rw [this, ← Real.rpow_sub hr0]
    congr 1
    ring
  rw [e, e2]
  have e3 : r ^ (-(2.19 * τ)) = r ^ (0.0195 * τ) * r ^ (-(2.2095 * τ)) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  rw [e3]
  have hq := (hp (-(2.2095 * τ))).le
  have : (30 / 0.21) * (Λ * W) ≤ r ^ (0.0195 * τ) := by
    have : (30 / 0.21 : ℝ) * (Λ * W) ≤ 143 * (Λ * W) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hΛ hW)
    exact this.trans hab
  exact mul_le_mul_of_nonneg_right this hq

end IsotropicDrift.Construction

end
