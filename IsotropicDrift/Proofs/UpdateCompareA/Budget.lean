/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# The error budget of `e.upd.compare`: the arithmetic (Section 11)

With `a = S^{1-d}`, `N = S^{1-d/2}` (`N² = a² S^d`), `t = r^{-0.2τ}` and `Θ = |B_6|`
(`|B_{6S}| = Θ S^d`), the four error fields and the flux have the sizes
`c₁ t N` (`F - Σπ_W p_W`), `c₂ t N` (`Σ t_W ∇π_W`), `c₃ (1+n) t N` (`ℛ₀`), `Λ² t N`
(`∇(Ψ_# - Ψ⁰)`) and `c₄ t N` (flux), `Λ = Λ_n = C_d^{n+1}`.  The budget of Stage 3 is at most
`Q Λ³ t N` and `Q Λ³ C_inc ≤ r^{0.02τ}` at large base scales.
-/

public section

namespace IsotropicDrift.UpdateCompareA

/-- `N² = a² S^d`. -/
theorem cmpA_N_sq {S : ℝ} (hS : 0 < S) (d : ℕ) :
    (S ^ (1 - (d : ℝ) / 2)) ^ 2 = (S ^ (1 - (d : ℝ))) ^ 2 * S ^ d := by
  rw [← Real.rpow_natCast (S ^ (1 - (d : ℝ) / 2)), ← Real.rpow_natCast (S ^ (1 - (d : ℝ))),
    ← Real.rpow_natCast S d, ← Real.rpow_mul hS.le, ← Real.rpow_mul hS.le,
    ← Real.rpow_add hS]
  congr 1
  push_cast
  ring

/-- `(S^{1/2-d})² S = a²`. -/
theorem cmpA_half_sq {S : ℝ} (hS : 0 < S) (d : ℕ) :
    (S ^ (1 / 2 - (d : ℝ))) ^ 2 * S = (S ^ (1 - (d : ℝ))) ^ 2 := by
  rw [← Real.rpow_natCast (S ^ (1 / 2 - (d : ℝ))), ← Real.rpow_natCast (S ^ (1 - (d : ℝ))),
    ← Real.rpow_mul hS.le, ← Real.rpow_mul hS.le]
  nth_rewrite 2 [← Real.rpow_one S]
  rw [← Real.rpow_add hS]
  congr 1
  push_cast
  ring

/-- `t² = r^{-0.4τ}` for `t = r^{-0.2τ}`. -/
theorem cmpA_t_sq {r τ : ℝ} (hr : 0 ≤ r) :
    (r ^ (-(0.2 * τ))) ^ 2 = r ^ (-(0.4 * τ)) := by
  rw [← Real.rpow_natCast (r ^ (-(0.2 * τ))), ← Real.rpow_mul hr]
  congr 1
  push_cast
  ring

/-- The `L²` size of `F - Σ_W π_W p_W` (two regions, Section 11). -/
theorem cmpA_rf_arith {d : ℕ} {S H a h N t CF Cπ Cv Θ κ : ℝ} (hS : 0 < S) (hH : 0 ≤ H)
    (hCv : 0 ≤ Cv) (hΘ : 0 ≤ Θ) (ha : a ^ 2 * S ^ d = N ^ 2) (hh : h ^ 2 * S = a ^ 2)
    (hd : 1 ≤ d) (hHS : H / S ≤ t ^ 2) (hκ : κ * H / S ≤ t ^ 2) :
    (2 ^ d * (Cπ * (CF * h * Real.sqrt (1.5 * Real.sqrt d * H)))) ^ 2 * (Θ * S ^ d) +
        (CF * a + 2 ^ d * (Cπ * (CF * a))) ^ 2 * (Cv * κ * H * S ^ (d - 1)) ≤
      (CF * Real.sqrt ((2 ^ d * Cπ) ^ 2 * (1.5 * Real.sqrt d) * Θ +
        (1 + 2 ^ d * Cπ) ^ 2 * Cv) * t * N) ^ 2 := by
  set A := (2 ^ d * Cπ) ^ 2 * (1.5 * Real.sqrt d) * Θ with hA
  set B := (1 + 2 ^ d * Cπ) ^ 2 * Cv with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hsq : Real.sqrt (1.5 * Real.sqrt d * H) ^ 2 = 1.5 * Real.sqrt d * H :=
    Real.sq_sqrt (by positivity)
  have hSd : S ^ d = S ^ (d - 1) * S := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have hh' : h ^ 2 = a ^ 2 / S := by rw [← hh]; field_simp
  have e1 : (2 ^ d * (Cπ * (CF * h * Real.sqrt (1.5 * Real.sqrt d * H)))) ^ 2 * (Θ * S ^ d) =
      CF ^ 2 * (a ^ 2 * S ^ d) * (A * (H / S)) := by
    have e : (2 ^ d * (Cπ * (CF * h * Real.sqrt (1.5 * Real.sqrt d * H)))) ^ 2 =
        (2 ^ d * Cπ) ^ 2 * CF ^ 2 * h ^ 2 * Real.sqrt (1.5 * Real.sqrt d * H) ^ 2 := by ring
    rw [e, hsq, hh', hA]
    ring
  have e2 : (CF * a + 2 ^ d * (Cπ * (CF * a))) ^ 2 * (Cv * κ * H * S ^ (d - 1)) =
      CF ^ 2 * (a ^ 2 * S ^ d) * (B * (κ * H / S)) := by
    have e : (CF * a + 2 ^ d * (Cπ * (CF * a))) ^ 2 =
        (1 + 2 ^ d * Cπ) ^ 2 * (CF ^ 2 * a ^ 2) := by ring
    rw [e, hB, hSd]
    field_simp
  rw [e1, e2, ha]
  have e3 : (CF * Real.sqrt (A + B) * t * N) ^ 2 =
      CF ^ 2 * N ^ 2 * (A * t ^ 2) + CF ^ 2 * N ^ 2 * (B * t ^ 2) := by
    have : Real.sqrt (A + B) ^ 2 = A + B := Real.sq_sqrt (add_nonneg hA0 hB0)
    have e : (CF * Real.sqrt (A + B) * t * N) ^ 2 =
        CF ^ 2 * N ^ 2 * (Real.sqrt (A + B) ^ 2 * t ^ 2) := by ring
    rw [e, this]
    ring
  rw [e3]
  have h0 : 0 ≤ CF ^ 2 * N ^ 2 := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHS hA0) h0)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκ hB0) h0)

/-- The `L²` size of `Σ_W t_W ∇π_W` (Section 11). -/
theorem cmpA_T_arith {d : ℕ} {S a N t CF C1 Θ κ β V : ℝ} (hS : 0 < S) (hΘ : 0 ≤ Θ)
    (ha : a ^ 2 * S ^ d = N ^ 2) (hκ0 : 0 ≤ κ) (hκ : κ ≤ t) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 15 / 2 * t) (hV : V = Θ * S ^ d) :
    2 * ((2 ^ d : ℕ) : ℝ) ^ 2 * C1 ^ 2 * (κ ^ 2 + 9 * β ^ 2) * (CF * a) ^ 2 * V ≤
      (Real.sqrt 1016 * 2 ^ d * C1 * CF * Real.sqrt Θ * t * N) ^ 2 := by
  have hSd : 0 ≤ S ^ d := (pow_pos hS d).le
  have h1 : κ ^ 2 + 9 * β ^ 2 ≤ 508 * t ^ 2 := by
    have h2 : κ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hκ0 hκ 2
    have h3 : β ^ 2 ≤ (15 / 2 * t) ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
    nlinarith only [h2, h3, sq_nonneg t]
  have e : (Real.sqrt 1016 * 2 ^ d * C1 * CF * Real.sqrt Θ * t * N) ^ 2 =
      2 * ((2 ^ d : ℕ) : ℝ) ^ 2 * C1 ^ 2 * (508 * t ^ 2) * CF ^ 2 * Θ * N ^ 2 := by
    have h1016 : Real.sqrt 1016 ^ 2 = 1016 := Real.sq_sqrt (by norm_num)
    have hΘs : Real.sqrt Θ ^ 2 = Θ := Real.sq_sqrt hΘ
    have e : (Real.sqrt 1016 * 2 ^ d * C1 * CF * Real.sqrt Θ * t * N) ^ 2 =
        Real.sqrt 1016 ^ 2 * (2 ^ d) ^ 2 * C1 ^ 2 * CF ^ 2 * Real.sqrt Θ ^ 2 * t ^ 2 *
          N ^ 2 := by ring
    rw [e, h1016, hΘs]
    push_cast
    ring
  rw [e, ← ha, hV]
  have h0 : 0 ≤ 2 * ((2 ^ d : ℕ) : ℝ) ^ 2 * C1 ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 h0
  have h5 : 0 ≤ (CF * a) ^ 2 * (Θ * S ^ d) := by positivity
  calc 2 * ((2 ^ d : ℕ) : ℝ) ^ 2 * C1 ^ 2 * (κ ^ 2 + 9 * β ^ 2) * (CF * a) ^ 2 * (Θ * S ^ d)
      = 2 * ((2 ^ d : ℕ) : ℝ) ^ 2 * C1 ^ 2 * (κ ^ 2 + 9 * β ^ 2) *
          ((CF * a) ^ 2 * (Θ * S ^ d)) := by ring
    _ ≤ 2 * ((2 ^ d : ℕ) : ℝ) ^ 2 * C1 ^ 2 * (508 * t ^ 2) * ((CF * a) ^ 2 * (Θ * S ^ d)) :=
        mul_le_mul_of_nonneg_right h4 h5
    _ = _ := by ring

/-- The `L²` size of the remainder `ℛ₀` of `e.upd.expand` (Section 11). -/
theorem cmpA_R_arith {d : ℕ} {S H a N t M Cv Θ κ n V : ℝ} (hS : 0 < S) (hCv : 0 ≤ Cv)
    (hΘ : 0 ≤ Θ) (ha : a ^ 2 * S ^ d = N ^ 2) (hd : 1 ≤ d) (hκ : κ * H / S ≤ t ^ 2)
    (hn : 0 ≤ n) (hV : V = Θ * S ^ d) :
    (M * t * a) ^ 2 * V + (M * (1 + n) * a) ^ 2 * (Cv * κ * H * S ^ (d - 1)) ≤
      (M * Real.sqrt (Θ + Cv) * (1 + n) * t * N) ^ 2 := by
  have hSd : S ^ d = S ^ (d - 1) * S := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have e2 : (M * (1 + n) * a) ^ 2 * (Cv * κ * H * S ^ (d - 1)) =
      M ^ 2 * (a ^ 2 * S ^ d) * ((1 + n) ^ 2 * Cv * (κ * H / S)) := by
    rw [hSd]
    field_simp
  have e1 : (M * t * a) ^ 2 * V = M ^ 2 * (a ^ 2 * S ^ d) * (t ^ 2 * Θ) := by
    rw [hV]
    ring
  rw [e1, e2, ha]
  have e3 : (M * Real.sqrt (Θ + Cv) * (1 + n) * t * N) ^ 2 =
      M ^ 2 * N ^ 2 * ((Θ + Cv) * (1 + n) ^ 2 * t ^ 2) := by
    have h : Real.sqrt (Θ + Cv) ^ 2 = Θ + Cv := Real.sq_sqrt (add_nonneg hΘ hCv)
    have e : (M * Real.sqrt (Θ + Cv) * (1 + n) * t * N) ^ 2 =
        M ^ 2 * N ^ 2 * (Real.sqrt (Θ + Cv) ^ 2 * (1 + n) ^ 2 * t ^ 2) := by ring
    rw [e, h]
  rw [e3]
  have h0 : 0 ≤ M ^ 2 * N ^ 2 := by positivity
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ h0
  have h1 : 1 ≤ (1 + n) ^ 2 := one_le_pow₀ (by linarith only [hn])
  have h2 : t ^ 2 * Θ ≤ Θ * (1 + n) ^ 2 * t ^ 2 := by
    have h := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg t) hΘ)
    nlinarith only [h]
  have h3 : (1 + n) ^ 2 * Cv * (κ * H / S) ≤ Cv * (1 + n) ^ 2 * t ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hκ (mul_nonneg (sq_nonneg (1 + n)) hCv)
    nlinarith only [h]
  nlinarith only [h2, h3]

/-- The size of the flux budget (Section 11). -/
theorem cmpA_flux_arith {d : ℕ} {S a N t CF Kc Θ κ Sg : ℝ} (hΘ : 0 ≤ Θ)
    (ha : a ^ 2 * S ^ d = N ^ 2) (hN : 0 ≤ N) (hCF : 0 ≤ CF) (hKc : 0 ≤ Kc) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ t)
    (hSg : Sg ≤ (CF * a) ^ 2 * (((2 ^ d : ℕ) : ℝ) * (Θ * S ^ d))) :
    κ * Kc * Real.sqrt Sg * Real.sqrt ((2 ^ d : ℕ) : ℝ) ≤
      Kc * 2 ^ d * CF * Real.sqrt Θ * t * N := by
  set m : ℝ := ((2 ^ d : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have h1 : Real.sqrt Sg ≤ CF * Real.sqrt Θ * N * Real.sqrt m := by
    refine (Real.sqrt_le_sqrt hSg).trans (le_of_eq ?_)
    have e : (CF * a) ^ 2 * (m * (Θ * S ^ d)) = (CF * N) ^ 2 * Θ * m := by
      rw [mul_pow CF N, ← ha]
      ring
    rw [e, Real.sqrt_mul (mul_nonneg (sq_nonneg _) hΘ), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg hCF hN)]
    ring
  have ht : 0 ≤ t := hκ0.trans hκ
  have hmm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0
  calc κ * Kc * Real.sqrt Sg * Real.sqrt m
      ≤ t * Kc * (CF * Real.sqrt Θ * N * Real.sqrt m) * Real.sqrt m := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hκ hKc) h1
          (Real.sqrt_nonneg _) (mul_nonneg ht hKc)) (Real.sqrt_nonneg _)
    _ = t * Kc * CF * Real.sqrt Θ * N * (Real.sqrt m * Real.sqrt m) := by ring
    _ = Kc * 2 ^ d * CF * Real.sqrt Θ * t * N := by
        rw [hmm, hm]
        push_cast
        ring

/-- The constant `Q` of the total budget. -/
@[expose] def cmpAQ (c1 c2 c3 c4 : ℝ) : ℝ := 5 * c1 + 9 * c2 + 9 * c3 + 4 * c4 + 9

/-- **The total budget** `ε₁ + ε_T + ε_R + ε_e + 2 C_f (F_c + ρ₁ + ρ₂) ≤ Q Λ³ T`. -/
theorem cmpA_total {c1 c2 c3 c4 n Λ Cf T : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3)
    (h4 : 0 ≤ c4) (hΛ : 1 ≤ Λ) (hnΛ : 1 + n ≤ Λ) (hCf : Cf ≤ 2 * Λ) (hn : 0 ≤ n)
    (hT : 0 ≤ T) :
    c1 * T + c2 * T + c3 * (1 + n) * T + Λ ^ 2 * T +
        2 * Cf * (c4 * T + c1 * T + 2 * (c2 * T + c3 * (1 + n) * T + Λ ^ 2 * T)) ≤
      cmpAQ c1 c2 c3 c4 * Λ ^ 3 * T := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have h13 : (1 : ℝ) ≤ Λ ^ 3 := one_le_pow₀ hΛ
  have hΛ3 : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ (by norm_num)
  have hΛ23 : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ (by norm_num)
  have hu : c3 * (1 + n) ≤ c3 * Λ := mul_le_mul_of_nonneg_left hnΛ h3
  have hA : c1 + c2 + c3 * (1 + n) + Λ ^ 2 ≤ (c1 + c2 + c3 + 1) * Λ ^ 3 := by
    have a := le_mul_of_one_le_right h1 h13
    have b := le_mul_of_one_le_right h2 h13
    have c := hu.trans (mul_le_mul_of_nonneg_left hΛ3 h3)
    nlinarith only [a, b, c, hΛ23]
  have hB0 : 0 ≤ c4 + c1 + 2 * (c2 + c3 * (1 + n) + Λ ^ 2) := by
    have : 0 ≤ c3 * (1 + n) := mul_nonneg h3 (by linarith only [hn])
    linarith only [h4, h1, h2, this, sq_nonneg Λ]
  have hB : c4 + c1 + 2 * (c2 + c3 * (1 + n) + Λ ^ 2) ≤
      (c4 + c1 + 2 * c2 + 2 * c3 + 2) * Λ ^ 2 := by
    have h12 : (1 : ℝ) ≤ Λ ^ 2 := one_le_pow₀ hΛ
    have hΛ2 : Λ ≤ Λ ^ 2 := le_self_pow₀ hΛ (by norm_num)
    have a := le_mul_of_one_le_right h4 h12
    have b := le_mul_of_one_le_right h1 h12
    have c := le_mul_of_one_le_right h2 h12
    have e := hu.trans (mul_le_mul_of_nonneg_left hΛ2 h3)
    nlinarith only [a, b, c, e]
  have hC : 2 * Cf * (c4 + c1 + 2 * (c2 + c3 * (1 + n) + Λ ^ 2)) ≤
      4 * (c4 + c1 + 2 * c2 + 2 * c3 + 2) * Λ ^ 3 := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hCf (by norm_num : (0 : ℝ) ≤ 2)) hB hB0
      (by positivity)
    refine h.trans_eq ?_
    ring
  have htot : c1 + c2 + c3 * (1 + n) + Λ ^ 2 +
      2 * Cf * (c4 + c1 + 2 * (c2 + c3 * (1 + n) + Λ ^ 2)) ≤ cmpAQ c1 c2 c3 c4 * Λ ^ 3 := by
    refine (add_le_add hA hC).trans_eq ?_
    unfold cmpAQ
    ring
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right htot hT)
  ring

/-- **The closing numerics** `A C_inc ≤ r^{0.02τ}` with `A = Q Λ_n³`, `Λ_n ≤ r^{δ₁/10}` and
`Q C_inc ≤ r^{0.01τ}`. -/
theorem cmpA_closing {r τ δ Λ Q Cinc : ℝ} (hr : 1 ≤ r) (hτ : 0 < τ) (hδ : δ ≤ τ / 200)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ r ^ (δ / 10))
    (hQ : Q * Cinc ≤ r ^ (0.01 * τ)) : Q * Λ ^ 3 * Cinc ≤ r ^ (0.02 * τ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h3 : Λ ^ 3 ≤ r ^ (0.01 * τ) := by
    refine (pow_le_pow_left₀ hΛ0 hΛ 3).trans ?_
    rw [← Real.rpow_natCast (r ^ (δ / 10)), ← Real.rpow_mul hr0.le]
    refine Real.rpow_le_rpow_of_exponent_le hr ?_
    push_cast
    linarith only [hδ, hτ]
  have h := mul_le_mul hQ h3 (pow_nonneg hΛ0 3) (Real.rpow_nonneg hr0.le _)
  have e : r ^ (0.01 * τ) * r ^ (0.01 * τ) = r ^ (0.02 * τ) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  rw [e] at h
  refine le_trans (le_of_eq ?_) h
  ring

end IsotropicDrift.UpdateCompareA
