/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
import IsotropicDrift.Proofs.Dirichlet.Rate
import IsotropicDrift.Foundations.Params.Exponents

/-!
# Absorbing the polynomial factors into the rate

The paper, Section 15: the total multiplier
`M⁴ (Ξ + ϑ + μ R^{δ/2} + μ^s)` of the comparison estimate is at most `C 3^{-γ m}`, where
`M ≤ C m^B` and the number `k` of exceptional balls is at most `C m²`.
-/

public section

open IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.Dirichlet

variable {d : ℕ}

private theorem rpow3_eq (c : ℝ) (m : ℕ) : (3 : ℝ) ^ (-(c * m)) = ((3 : ℝ) ^ m) ^ (-c) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

private theorem term_bound {M X D c C Q Pm Z : ℝ} (hM4 : M ^ 4 ≤ D * Pm) (hX : X ≤ c * Z)
    (hX0 : 0 ≤ X) (hPm : 0 ≤ Pm) (hD : 0 ≤ D) (hc : 0 ≤ c) (hZ : Pm * Z ≤ C * Q) :
    M ^ 4 * X ≤ D * c * C * Q := by
  calc M ^ 4 * X ≤ (D * Pm) * (c * Z) :=
        mul_le_mul hM4 hX hX0 (mul_nonneg hD hPm)
    _ = D * c * (Pm * Z) := by ring
    _ ≤ D * c * (C * Q) := mul_le_mul_of_nonneg_left hZ (mul_nonneg hD hc)
    _ = D * c * C * Q := by ring

/-- The multiplier of the comparison estimate: for `R = 3^m`, the exponent-`3^{-γ m}` bound. -/
theorem rate_total (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α) {p s : ℝ}
    (hp : (d : ℝ) < p) (hs : 0 < s) (hs1 : s ≤ 1) (Ca Cy Ck Cc : ℝ) (hCa : 0 ≤ Ca)
    (hCy : 0 ≤ Cy) (hCk : 0 ≤ Ck) (hCc : 0 ≤ Cc) (cdep B CB : ℝ) (hcdep : 0 ≤ cdep)
    (hB : 0 ≤ B) :
    ∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ m : ℕ, 1 ≤ m → ∀ M k : ℝ, 0 ≤ M → M ≤ cdep * (m : ℝ) ^ B → 0 ≤ k →
      k ≤ max CB 0 * (m : ℝ) ^ 2 →
      M ^ 4 * (Ca * ((1 + Real.sqrt k) * ((3 : ℝ) ^ m) ^ (-(K.tau α / 16)) +
          ((3 : ℝ) ^ m) ^ (-(K.tau α * (1 - (d : ℝ) / p) / 4))) +
        Cy * (max CB 0 * (3 : ℝ) ^ (-(K.tau α * m / 5))) +
        Ck * (Real.sqrt k * ((3 : ℝ) ^ m) ^ (-(K.tau α / 16))) +
        Cc * (max CB 1 * (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4)) * ((3 : ℝ) ^ m) ^ (K.delta α / 2)) +
        Cc * (max CB 1 * (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4))) ^ s) ≤
      Cθ * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m)) := by
  have _ := hcdep
  have _ := hB
  obtain ⟨C1, hC1, h1⟩ := exists_poly_rpow_bound (4 * B + 1)
    (mainRate_lt_tau_div_sixteen (K := K) hd hα hp (s := s))
  obtain ⟨C2, hC2, h2⟩ := exists_poly_rpow_bound (4 * B)
    (mainRate_lt_tau_theta (K := K) hd hα hp (s := s))
  obtain ⟨C3, hC3, h3⟩ := exists_poly_rpow_bound (4 * B)
    (mainRate_lt_tau_div_five (K := K) hd hα hp (s := s))
  obtain ⟨C4, hC4, h4⟩ := exists_poly_rpow_bound (4 * B)
    (mainRate_lt_tau_sq_sub_delta (K := K) hd hα (p := p) hs1)
  obtain ⟨C5, hC5, h5⟩ := exists_poly_rpow_bound (4 * B)
    (mainRate_lt_s_tau_sq (K := K) (p := p) hα hs)
  set S := Real.sqrt (max CB 0) with hS
  set τ := K.tau α with hτ
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hCB0 : 0 ≤ max CB 0 := le_max_right _ _
  have hCB1 : 0 ≤ max CB 1 := le_trans zero_le_one (le_max_right _ _)
  refine ⟨cdep ^ 4 * (Ca * (1 + S) * C1 + Ca * 1 * C2 + Cy * max CB 0 * C3 + Ck * S * C1 +
    Cc * max CB 1 * C4 + Cc * (max CB 1) ^ s * C5), ?_, ?_⟩
  · positivity
  intro m hm M k hM0 hM hk0 hk
  set Qm : ℝ := (3 : ℝ) ^ (-(mainRate d τ p s * m)) with hQ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hPm : ((m : ℝ) ^ B) ^ 4 = (m : ℝ) ^ (4 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num; ring_nf
  have hM4 : M ^ 4 ≤ cdep ^ 4 * (m : ℝ) ^ (4 * B) := by
    rw [← hPm, ← mul_pow]
    exact pow_le_pow_left₀ hM0 hM 4
  have hPm0 : 0 ≤ (m : ℝ) ^ (4 * B) := by positivity
  have hD : 0 ≤ cdep ^ 4 := by positivity
  have hmul : ∀ a : ℝ, (m : ℝ) ^ (4 * B) * ((m : ℝ) * a) = (m : ℝ) ^ (4 * B + 1) * a := by
    intro a
    rw [Real.rpow_add_one hm0.ne']; ring
  have hsk : Real.sqrt k ≤ S * m := by
    rw [hS, ← Real.sqrt_sq hm0.le, ← Real.sqrt_mul hCB0]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsk0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hA1 : 0 ≤ ((3 : ℝ) ^ m) ^ (-(τ / 16)) := by positivity
  have hA2 : 0 ≤ ((3 : ℝ) ^ m) ^ (-(τ * (1 - (d : ℝ) / p) / 4)) := by positivity
  have e1 : (3 : ℝ) ^ (-(τ * m / 5)) = ((3 : ℝ) ^ m) ^ (-(τ / 5)) := by
    rw [← rpow3_eq]; congr 2; ring
  have e2 : (3 : ℝ) ^ (-(τ ^ 2 * m / 4)) = ((3 : ℝ) ^ m) ^ (-(τ ^ 2 / 4)) := by
    rw [← rpow3_eq]; congr 2; ring
  have e3 : ((3 : ℝ) ^ m) ^ (-(τ ^ 2 / 4)) * ((3 : ℝ) ^ m) ^ (K.delta α / 2) =
      ((3 : ℝ) ^ m) ^ (-(τ ^ 2 / 4 - K.delta α / 2)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have e4 : (max CB 1 * ((3 : ℝ) ^ m) ^ (-(τ ^ 2 / 4))) ^ s =
      (max CB 1) ^ s * ((3 : ℝ) ^ m) ^ (-(s * τ ^ 2 / 4)) := by
    rw [Real.mul_rpow hCB1 (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have t1 : M ^ 4 * (Ca * ((1 + Real.sqrt k) * ((3 : ℝ) ^ m) ^ (-(τ / 16)))) ≤
      cdep ^ 4 * (Ca * (1 + S)) * C1 * Qm := by
    refine term_bound hM4 ?_ (by positivity) hPm0 hD (by positivity) ?_
      (Z := (m : ℝ) * ((3 : ℝ) ^ m) ^ (-(τ / 16)))
    · have : 1 + Real.sqrt k ≤ (1 + S) * m := by linarith only [hsk, hm1]
      calc _ ≤ Ca * ((1 + S) * m * ((3 : ℝ) ^ m) ^ (-(τ / 16))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hA1) hCa
        _ = _ := by ring
    · rw [hmul]; exact h1 m hm
  have t2 : M ^ 4 * (Ca * ((3 : ℝ) ^ m) ^ (-(τ * (1 - (d : ℝ) / p) / 4))) ≤
      cdep ^ 4 * (Ca * 1) * C2 * Qm := by
    refine term_bound hM4 ?_ (by positivity) hPm0 hD (by positivity) (h2 m hm)
    rw [mul_one]
  have t3 : M ^ 4 * (Cy * (max CB 0 * (3 : ℝ) ^ (-(τ * m / 5)))) ≤
      cdep ^ 4 * (Cy * max CB 0) * C3 * Qm := by
    refine term_bound hM4 ?_ (by positivity) hPm0 hD (by positivity) (h3 m hm)
    rw [e1]; exact le_of_eq (by ring)
  have t4 : M ^ 4 * (Ck * (Real.sqrt k * ((3 : ℝ) ^ m) ^ (-(τ / 16)))) ≤
      cdep ^ 4 * (Ck * S) * C1 * Qm := by
    refine term_bound hM4 ?_ (by positivity) hPm0 hD (by positivity) ?_
      (Z := (m : ℝ) * ((3 : ℝ) ^ m) ^ (-(τ / 16)))
    · calc _ ≤ Ck * (S * m * ((3 : ℝ) ^ m) ^ (-(τ / 16))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsk hA1) hCk
        _ = _ := by ring
    · rw [hmul]; exact h1 m hm
  have t5 : M ^ 4 * (Cc * (max CB 1 * (3 : ℝ) ^ (-(τ ^ 2 * m / 4)) *
      ((3 : ℝ) ^ m) ^ (K.delta α / 2))) ≤ cdep ^ 4 * (Cc * max CB 1) * C4 * Qm := by
    refine term_bound hM4 ?_ (by positivity) hPm0 hD (by positivity) (h4 m hm)
    rw [e2, mul_assoc (max CB 1), e3]; exact le_of_eq (by ring)
  have t6 : M ^ 4 * (Cc * (max CB 1 * (3 : ℝ) ^ (-(τ ^ 2 * m / 4))) ^ s) ≤
      cdep ^ 4 * (Cc * (max CB 1) ^ s) * C5 * Qm := by
    refine term_bound hM4 ?_ (by positivity) hPm0 hD (by positivity) (h5 m hm)
    rw [e2, e4]; exact le_of_eq (by ring)
  have hsplit : M ^ 4 * (Ca * ((1 + Real.sqrt k) * ((3 : ℝ) ^ m) ^ (-(τ / 16)) +
          ((3 : ℝ) ^ m) ^ (-(τ * (1 - (d : ℝ) / p) / 4))) +
        Cy * (max CB 0 * (3 : ℝ) ^ (-(τ * m / 5))) +
        Ck * (Real.sqrt k * ((3 : ℝ) ^ m) ^ (-(τ / 16))) +
        Cc * (max CB 1 * (3 : ℝ) ^ (-(τ ^ 2 * m / 4)) * ((3 : ℝ) ^ m) ^ (K.delta α / 2)) +
        Cc * (max CB 1 * (3 : ℝ) ^ (-(τ ^ 2 * m / 4))) ^ s) =
      M ^ 4 * (Ca * ((1 + Real.sqrt k) * ((3 : ℝ) ^ m) ^ (-(τ / 16)))) +
      M ^ 4 * (Ca * ((3 : ℝ) ^ m) ^ (-(τ * (1 - (d : ℝ) / p) / 4))) +
      M ^ 4 * (Cy * (max CB 0 * (3 : ℝ) ^ (-(τ * m / 5)))) +
      M ^ 4 * (Ck * (Real.sqrt k * ((3 : ℝ) ^ m) ^ (-(τ / 16)))) +
      M ^ 4 * (Cc * (max CB 1 * (3 : ℝ) ^ (-(τ ^ 2 * m / 4)) *
        ((3 : ℝ) ^ m) ^ (K.delta α / 2))) +
      M ^ 4 * (Cc * (max CB 1 * (3 : ℝ) ^ (-(τ ^ 2 * m / 4))) ^ s) := by ring
  rw [hsplit]
  linarith [t1, t2, t3, t4, t5, t6]

end IsotropicDrift.Proofs.Dirichlet
