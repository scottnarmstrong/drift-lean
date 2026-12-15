/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStep7.Numerics
public import IsotropicDrift.Proofs.UpdateBoundsA.Arith
import IsotropicDrift.Proofs.UpdateStep7.Iterate
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# `p.update`, Step 7: the last numerical chain (Section 11)

`12 ε_n L^{-1.7} + 12 Λ_n M ε_n L^{-1/4} + C Λ_n² η L r^{1-α+5δ₁} ≤ ½ ε_{n+1} L_{n+1}^{-5/4}` at a
large base scale, from `ε_{n+1} = ε_n L^{-τ}`, `L_{n+1} ≤ 3 L^{1+τ/2}`, `r^{τ/2} ≤ L ≤ 3 r^{τ/2}`.
-/

public section

namespace IsotropicDrift.Construction.UpdateStep7

variable {d : ℕ}

private theorem fn_r_pos (p : ConstructionParams d) (n : ℕ) : 0 < p.S.r n := by
  unfold ScaleParameters.r; positivity

/-- `L_k ≤ 3 r_k^{τ/2}` (`m_{k+1} < (1 + τ/2) m_k + 1`). -/
theorem bigL_le_three_rpow (p : ConstructionParams d) (k : ℕ) :
    p.S.bigL k ≤ 3 * p.S.r k ^ (p.K.tau p.α / 2) := by
  have hm := UpdateRecords.exponent_mono p.S (Nat.le_succ k)
  have hlt : (p.S.m (k + 1) : ℝ) < (1 + p.K.tau p.α / 2) * (p.S.m k : ℝ) + 1 := by
    change (p.S.mShifted (k + 2 + 1) : ℝ) < (1 + p.K.tau p.α / 2) * (p.S.mShifted (k + 2) : ℝ) + 1
    rw [ScaleParameters.mShifted]
    have := p.K.tau_pos p.S.one_lt_alpha
    exact Nat.ceil_lt_add_one (by positivity)
  have hL : p.S.bigL k = (3 : ℝ) ^ ((p.S.m (k + 1) - p.S.m k : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, ScaleParameters.bigL, ScaleParameters.r, ScaleParameters.r,
      pow_sub₀ _ (by norm_num) hm, div_eq_mul_inv]
  have hr : p.S.r k ^ (p.K.tau p.α / 2) = (3 : ℝ) ^ ((p.S.m k : ℝ) * (p.K.tau p.α / 2)) := by
    rw [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [hL, hr]
  calc (3 : ℝ) ^ ((p.S.m (k + 1) - p.S.m k : ℕ) : ℝ)
      ≤ (3 : ℝ) ^ (1 + (p.S.m k : ℝ) * (p.K.tau p.α / 2)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [Nat.cast_sub hm]
        linarith only [hlt]
    _ = 3 * (3 : ℝ) ^ ((p.S.m k : ℝ) * (p.K.tau p.α / 2)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]

/-- `L_{n+1} ≤ 3 L_n^{1+τ/2}`. -/
theorem bigL_succ_le (p : ConstructionParams d) (n : ℕ) :
    p.S.bigL (n + 1) ≤ 3 * p.S.bigL n ^ (1 + p.K.tau p.α / 2) := by
  have h1 := bigL_le_three_rpow p (n + 1)
  have hr := fn_r_pos p n
  have hL := step7_rpow_le_bigL p n
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hLpos : 0 < p.S.bigL n := lt_of_lt_of_le (Real.rpow_pos_of_pos hr _) hL
  have hT : p.S.r (n + 1) = p.S.bigL n * p.S.r n := by
    unfold ScaleParameters.bigL; field_simp
  refine h1.trans ?_
  rw [hT, Real.mul_rpow hLpos.le hr.le]
  have : p.S.bigL n ^ (1 + p.K.tau p.α / 2) = p.S.bigL n * p.S.bigL n ^ (p.K.tau p.α / 2) := by
    rw [Real.rpow_add hLpos, Real.rpow_one]
  rw [this]
  have h2 : p.S.bigL n ^ (p.K.tau p.α / 2) * p.S.r n ^ (p.K.tau p.α / 2) ≤
      p.S.bigL n * p.S.bigL n ^ (p.K.tau p.α / 2) := by
    rw [mul_comm (p.S.bigL n)]
    exact mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hLpos.le _)
  linarith only [h2]

/-- `ε_{n+1} = ε_n L_n^{-τ}`. -/
theorem eps_succ_eq (p : ConstructionParams d) (n : ℕ) :
    p.S.eps (n + 1) = p.S.eps n * p.S.bigL n ^ (-p.K.tau p.α) := by
  have hr := fn_r_pos p n
  have hT : p.S.r (n + 1) = p.S.bigL n * p.S.r n := by
    unfold ScaleParameters.bigL; field_simp
  have hLpos : 0 < p.S.bigL n := div_pos (fn_r_pos p (n + 1)) hr
  unfold ScaleParameters.eps
  rw [hT, Real.mul_rpow hLpos.le hr.le]
  ring

/-- `3^{5/4} ≤ 4`. -/
theorem three_rpow_le_four : (3 : ℝ) ^ (5 / 4 : ℝ) ≤ 4 := by
  have h : ((3 : ℝ) ^ (5 / 4 : ℝ)) ^ 4 = 3 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
  rw [h]; norm_num

/-- **The right-hand side**: `⅛ ε_n L^{-5/4-1.7τ} ≤ ½ ε_{n+1} L_{n+1}^{-5/4}`. -/
theorem rhs_lower (p : ConstructionParams d) (n : ℕ) :
    1 / 8 * (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ) - 1.7 * p.K.tau p.α)) ≤
      1 / 2 * p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) := by
  have hr := fn_r_pos p n
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hL1 := one_le_bigL p n
  have hLpos : 0 < p.S.bigL n := lt_of_lt_of_le one_pos hL1
  have hL'pos : 0 < p.S.bigL (n + 1) := lt_of_lt_of_le one_pos (one_le_bigL p (n + 1))
  have hε : 0 ≤ p.S.eps n := by
    unfold ScaleParameters.eps; exact div_nonneg (Real.rpow_nonneg hr.le _) (by norm_num)
  have h1 := bigL_succ_le p n
  have h3pos : 0 < 3 * p.S.bigL n ^ (1 + p.K.tau p.α / 2) := by positivity
  -- `L'^{-5/4} ≥ (3 L^{1+τ/2})^{-5/4}`
  have h2 : (3 * p.S.bigL n ^ (1 + p.K.tau p.α / 2)) ^ (-(5 / 4 : ℝ)) ≤
      p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) := by
    rw [Real.rpow_neg h3pos.le, Real.rpow_neg hL'pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hL'pos _) (Real.rpow_le_rpow hL'pos.le h1 (by norm_num))
  have h4 : (3 * p.S.bigL n ^ (1 + p.K.tau p.α / 2)) ^ (-(5 / 4 : ℝ)) =
      (3 : ℝ) ^ (-(5 / 4 : ℝ)) * p.S.bigL n ^ (-(5 / 4 : ℝ) * (1 + p.K.tau p.α / 2)) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hLpos.le _), ← Real.rpow_mul hLpos.le,
      mul_comm (1 + p.K.tau p.α / 2)]
  have h5 : (1 / 4 : ℝ) ≤ (3 : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num)]
    have := three_rpow_le_four
    have hp : 0 < (3 : ℝ) ^ (5 / 4 : ℝ) := by positivity
    calc (1 / 4 : ℝ) = 4⁻¹ := by norm_num
      _ ≤ ((3 : ℝ) ^ (5 / 4 : ℝ))⁻¹ := inv_anti₀ hp this
  have h6 : p.S.bigL n ^ (-(5 / 4 : ℝ) - 1.7 * p.K.tau p.α) ≤
      p.S.bigL n ^ (-p.K.tau p.α) * p.S.bigL n ^ (-(5 / 4 : ℝ) * (1 + p.K.tau p.α / 2)) := by
    rw [← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hτ])
  rw [eps_succ_eq]
  have h7 : 0 ≤ p.S.bigL n ^ (-p.K.tau p.α) := Real.rpow_nonneg hLpos.le _
  have h8 : 0 ≤ p.S.bigL n ^ (-(5 / 4 : ℝ) * (1 + p.K.tau p.α / 2)) :=
    Real.rpow_nonneg hLpos.le _
  calc 1 / 8 * (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ) - 1.7 * p.K.tau p.α))
      ≤ 1 / 8 * (p.S.eps n * (p.S.bigL n ^ (-p.K.tau p.α) *
          p.S.bigL n ^ (-(5 / 4 : ℝ) * (1 + p.K.tau p.α / 2)))) := by gcongr
    _ = 1 / 2 * (p.S.eps n * p.S.bigL n ^ (-p.K.tau p.α)) *
          ((1 / 4 : ℝ) * p.S.bigL n ^ (-(5 / 4 : ℝ) * (1 + p.K.tau p.α / 2))) := by ring
    _ ≤ 1 / 2 * (p.S.eps n * p.S.bigL n ^ (-p.K.tau p.α)) *
          ((3 : ℝ) ^ (-(5 / 4 : ℝ)) * p.S.bigL n ^ (-(5 / 4 : ℝ) * (1 + p.K.tau p.α / 2))) := by
        gcongr
    _ = 1 / 2 * (p.S.eps n * p.S.bigL n ^ (-p.K.tau p.α)) *
          (3 * p.S.bigL n ^ (1 + p.K.tau p.α / 2)) ^ (-(5 / 4 : ℝ)) := by rw [h4]
    _ ≤ 1 / 2 * (p.S.eps n * p.S.bigL n ^ (-p.K.tau p.α)) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) := by
        gcongr

/-- `288 ≤ a^{2/5}` for `a ≥ 10^8`. -/
theorem le_rpow_of_large {a : ℝ} (ha : 10 ^ 8 ≤ a) : 288 ≤ a ^ (2 / 5 : ℝ) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast (a ^ (2 / 5 : ℝ)), ← Real.rpow_mul ha0.le]
  norm_num
  nlinarith only [ha]

/-- **The three terms** are each at most `1/24` of `ε_n L^{-5/4-1.7τ}`. -/
theorem terms_le (hd : 3 ≤ d) (p : ConstructionParams d) (n : ℕ) (C : ℝ) (hη0 : 0 ≤ p.η)
    (hη : p.η ≤ 1) (hΛ : p.E.cDepth ^ (n + 1) ≤ p.S.r n ^ (p.K.delta1 p.α / 10))
    (hA : 10 ^ 8 * (|C| + 1) ≤ p.S.r n ^ (p.K.tau p.α / 2)) :
    12 * p.S.eps n * p.S.bigL n ^ (-(17 / 10 : ℝ)) +
        12 * p.E.cDepth ^ (n + 1) * Mraw p.S n * p.S.eps n * p.S.bigL n ^ (-(1 / 4 : ℝ)) +
        C * (p.E.cDepth ^ (n + 1)) ^ 2 * p.η * p.S.bigL n *
          p.S.r n ^ (1 - p.α + 5 * p.K.delta1 p.α) ≤
      1 / 8 * (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ) - 1.7 * p.K.tau p.α)) := by
  have hr := fn_r_pos p n
  have hr1 : 1 ≤ p.S.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hτ1 : p.K.tau p.α ≤ 1 / 128 := (p.K.tau_bounds (α := p.α)).1
  have hδ : p.K.delta1 p.α ≤ p.K.tau p.α / 6000 := by
    rw [p.K.delta1_eq]
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_le_div_of_nonneg_left hτ.le (by norm_num) (by linarith only [hd'])
  have hδ0 : 0 ≤ p.K.delta1 p.α := by
    rw [DimensionalConstants.delta1]; unfold nSub; positivity
  have hLa := step7_rpow_le_bigL p n
  have hLb := bigL_le_three_rpow p n
  set a := p.S.r n ^ (p.K.tau p.α / 2) with ha
  set L := p.S.bigL n with hL
  set r := p.S.r n with hrdef
  set τ := p.K.tau p.α with hτdef
  set ε := p.S.eps n with hεdef
  have ha8 : 10 ^ 8 ≤ a := by
    have : (1 : ℝ) ≤ |C| + 1 := by linarith only [abs_nonneg C]
    nlinarith only [hA, this]
  have ha1 : 1 ≤ a := le_trans (by norm_num) ha8
  have hL1 : 1 ≤ L := ha1.trans hLa
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL1
  have hε0 : 0 ≤ ε := by
    rw [hεdef]; unfold ScaleParameters.eps; exact div_nonneg (Real.rpow_nonneg hr.le _) (by norm_num)
  have hεeq : ε = r ^ (-τ) / 10 ^ 4 := rfl
  have hZ : 0 ≤ ε * L ^ (-(5 / 4 : ℝ) - 1.7 * τ) := mul_nonneg hε0 (Real.rpow_nonneg hLpos.le _)
  -- `T1`
  have hT1 : 12 * ε * L ^ (-(17 / 10 : ℝ)) ≤ 1 / 24 * (ε * L ^ (-(5 / 4 : ℝ) - 1.7 * τ)) := by
    have h288 : 288 ≤ L ^ (2 / 5 : ℝ) :=
      (le_rpow_of_large ha8).trans (Real.rpow_le_rpow (by positivity) hLa (by norm_num))
    have h1 : L ^ (-(17 / 10 : ℝ)) ≤ L ^ (-(2 / 5 : ℝ)) * L ^ (-(5 / 4 : ℝ) - 1.7 * τ) := by
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hτ1])
    have h2 : L ^ (-(2 / 5 : ℝ)) ≤ 1 / 288 := by
      rw [Real.rpow_neg hLpos.le, one_div]
      exact inv_anti₀ (by norm_num) h288
    have h3 : 0 ≤ L ^ (-(5 / 4 : ℝ) - 1.7 * τ) := Real.rpow_nonneg hLpos.le _
    calc 12 * ε * L ^ (-(17 / 10 : ℝ)) ≤ 12 * ε * (1 / 288 * L ^ (-(5 / 4 : ℝ) - 1.7 * τ)) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_right h2 h3)
      _ = _ := by ring
  have hrτ : ∀ k : ℝ, r ^ (k * τ) = a ^ (2 * k) := fun k => by
    rw [ha, ← Real.rpow_mul hr.le]; congr 1; ring
  have hΛ0 : 0 ≤ p.E.cDepth ^ (n + 1) := pow_nonneg (zero_le_one.trans p.E.one_le_cDepth) _
  set Λ := p.E.cDepth ^ (n + 1) with hΛdef
  have hr2 : r ^ τ = a ^ (2 : ℝ) := by
    have := hrτ 1
    rwa [one_mul, mul_one] at this
  have hΛτ' : Λ ≤ a ^ (2 : ℝ) := by
    refine hΛ.trans ((Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hδ, hτ])).trans_eq hr2)
  have hΛr : Λ ≤ r ^ τ :=
    hΛ.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hδ, hτ]))
  have hΛε : Λ * ε ≤ 1 / 10 ^ 4 := by
    have h1 : r ^ τ * r ^ (-τ) = 1 := by
      rw [← Real.rpow_add hr]; simp
    calc Λ * ε = Λ * (r ^ (-τ) / 10 ^ 4) := by rw [hεeq]
      _ ≤ r ^ τ * (r ^ (-τ) / 10 ^ 4) :=
          mul_le_mul_of_nonneg_right hΛr (by positivity)
      _ = (r ^ τ * r ^ (-τ)) / 10 ^ 4 := by ring
      _ = 1 / 10 ^ 4 := by rw [h1]
  -- `T2`
  have hT2 : 12 * Λ * Mraw p.S n * ε * L ^ (-(1 / 4 : ℝ)) ≤
      1 / 24 * (ε * L ^ (-(5 / 4 : ℝ) - 1.7 * τ)) := by
    have hM : Mraw p.S n = L ^ (1 / ((nSub d : ℕ) : ℝ)) * ε * L ^ (-(5 / 4 : ℝ)) := rfl
    have hN : (30 : ℝ) ≤ (nSub d : ℝ) := by
      have : 30 ≤ nSub d := by unfold nSub; omega
      exact_mod_cast this
    have hN' : 1 / ((nSub d : ℕ) : ℝ) ≤ 1 / 30 := one_div_le_one_div_of_le (by norm_num) hN
    have h1 : L ^ (1 / ((nSub d : ℕ) : ℝ)) * L ^ (-(5 / 4 : ℝ)) * L ^ (-(1 / 4 : ℝ)) ≤
        L ^ (-(5 / 4 : ℝ) - 1.7 * τ) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hN', hτ1])
    have hY : 0 ≤ L ^ (1 / ((nSub d : ℕ) : ℝ)) * L ^ (-(5 / 4 : ℝ)) * L ^ (-(1 / 4 : ℝ)) := by
      positivity
    calc 12 * Λ * Mraw p.S n * ε * L ^ (-(1 / 4 : ℝ))
        = (12 * (Λ * ε)) * (ε * (L ^ (1 / ((nSub d : ℕ) : ℝ)) * L ^ (-(5 / 4 : ℝ)) *
            L ^ (-(1 / 4 : ℝ)))) := by rw [hM]; ring
      _ ≤ (1 / 24) * (ε * L ^ (-(5 / 4 : ℝ) - 1.7 * τ)) :=
          mul_le_mul (by linarith only [hΛε]) (mul_le_mul_of_nonneg_left h1 hε0)
            (mul_nonneg hε0 hY) (by norm_num)
  -- `T3`
  have hT3 : C * Λ ^ 2 * p.η * L * r ^ (1 - p.α + 5 * p.K.delta1 p.α) ≤
      1 / 24 * (ε * L ^ (-(5 / 4 : ℝ) - 1.7 * τ)) := by
    have ha0 : 0 < a := lt_of_lt_of_le one_pos ha1
    have hp : ∀ x y : ℝ, a ^ x * a ^ y = a ^ (x + y) := fun x y => (Real.rpow_add ha0 x y).symm
    have hΛa : Λ ≤ a ^ 2 := by rw [← Real.rpow_two]; exact hΛτ'
    have hLa2 : L ≤ a ^ 2 := by nlinarith only [hLb, ha8]
    have hX : r ^ (1 - p.α + 5 * p.K.delta1 p.α) ≤ a ^ (-30 : ℝ) := by
      have h1 : r ^ (1 - p.α + 5 * p.K.delta1 p.α) ≤ r ^ (-(15 * τ)) :=
        Real.rpow_le_rpow_of_exponent_le hr1 (exponent_le hd p)
      have h2 : r ^ (-(15 * τ)) = a ^ (-30 : ℝ) := by
        have := hrτ (-15)
        rw [show (-15 : ℝ) * τ = -(15 * τ) by ring] at this
        rw [this]; norm_num
      exact h1.trans_eq h2
    have hQ0 : 0 ≤ Λ ^ 2 * p.η * L * r ^ (1 - p.α + 5 * p.K.delta1 p.α) := by positivity
    have hQ : Λ ^ 2 * p.η * L * r ^ (1 - p.α + 5 * p.K.delta1 p.α) ≤
        (a ^ 2) ^ 2 * 1 * a ^ 2 * a ^ (-30 : ℝ) := by
      gcongr
    have hlow : a ^ (-5 : ℝ) ≤ L ^ (-(5 / 4 : ℝ) - 1.7 * τ) := by
      have h1 : L ^ (-(5 / 2 : ℝ)) ≤ L ^ (-(5 / 4 : ℝ) - 1.7 * τ) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hτ1])
      have h2 : (a ^ 2) ^ (-(5 / 2 : ℝ)) ≤ L ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hLpos hLa2 (by norm_num)
      have h3 : (a ^ 2) ^ (-(5 / 2 : ℝ)) = a ^ (-5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
      exact h3 ▸ h2.trans h1
    have hεa : ε = a ^ (-2 : ℝ) / 10 ^ 4 := by
      have := hrτ (-1)
      rw [show (-1 : ℝ) * τ = -τ by ring] at this
      rw [hεeq, this]; norm_num
    have hC1 : |C| * a⁻¹ ≤ 1 / 10 ^ 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ ha0]
      nlinarith only [hA, abs_nonneg C]
    have ha17 : a ^ (-17 : ℝ) ≤ a⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    have hkey : |C| * ((a ^ 2) ^ 2 * 1 * a ^ 2 * a ^ (-30 : ℝ)) ≤
        1 / 24 * (ε * a ^ (-5 : ℝ)) := by
      have e1 : (a ^ 2) ^ 2 * 1 * a ^ 2 * a ^ (-30 : ℝ) = a ^ (-24 : ℝ) := by
        rw [show (a ^ 2) ^ 2 * 1 * a ^ 2 = a ^ (6 : ℝ) by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring, hp]; norm_num
      have e2 : 1 / 24 * (ε * a ^ (-5 : ℝ)) = a ^ (-7 : ℝ) / (24 * 10 ^ 4) := by
        have h7 : a ^ (-7 : ℝ) = a ^ (-2 : ℝ) * a ^ (-5 : ℝ) := by rw [hp]; norm_num
        rw [hεa, h7]; ring
      rw [e1, e2]
      have e3 : a ^ (-24 : ℝ) = a ^ (-7 : ℝ) * a ^ (-17 : ℝ) := by rw [hp]; norm_num
      rw [e3, le_div_iff₀ (by norm_num)]
      have h7 : 0 ≤ a ^ (-7 : ℝ) := Real.rpow_nonneg ha0.le _
      have : |C| * (a ^ (-7 : ℝ) * a ^ (-17 : ℝ)) * (24 * 10 ^ 4) =
          (24 * 10 ^ 4 * (|C| * a ^ (-17 : ℝ))) * a ^ (-7 : ℝ) := by ring
      rw [this]
      have h8 : |C| * a ^ (-17 : ℝ) ≤ 1 / 10 ^ 8 :=
        (mul_le_mul_of_nonneg_left ha17 (abs_nonneg C)).trans hC1
      nlinarith only [h8, h7]
    calc C * Λ ^ 2 * p.η * L * r ^ (1 - p.α + 5 * p.K.delta1 p.α)
        = C * (Λ ^ 2 * p.η * L * r ^ (1 - p.α + 5 * p.K.delta1 p.α)) := by ring
      _ ≤ |C| * (Λ ^ 2 * p.η * L * r ^ (1 - p.α + 5 * p.K.delta1 p.α)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hQ0
      _ ≤ |C| * ((a ^ 2) ^ 2 * 1 * a ^ 2 * a ^ (-30 : ℝ)) := by gcongr
      _ ≤ 1 / 24 * (ε * a ^ (-5 : ℝ)) := hkey
      _ ≤ 1 / 24 * (ε * L ^ (-(5 / 4 : ℝ) - 1.7 * τ)) := by gcongr
  linarith only [hT1, hT2, hT3]

/-- **The last chain** (Section 11). -/
theorem final_numeric (hd : 3 ≤ d) (p : ConstructionParams d) (n : ℕ) (C : ℝ) (hη0 : 0 ≤ p.η)
    (hη : p.η ≤ 1) (hΛ : p.E.cDepth ^ (n + 1) ≤ p.S.r n ^ (p.K.delta1 p.α / 10))
    (hA : 10 ^ 8 * (|C| + 1) ≤ p.S.r n ^ (p.K.tau p.α / 2)) :
    12 * p.S.eps n * p.S.bigL n ^ (-(17 / 10 : ℝ)) +
        12 * p.E.cDepth ^ (n + 1) * Mraw p.S n * p.S.eps n * p.S.bigL n ^ (-(1 / 4 : ℝ)) +
        C * (p.E.cDepth ^ (n + 1)) ^ 2 * p.η * p.S.bigL n *
          p.S.r n ^ (1 - p.α + 5 * p.K.delta1 p.α) ≤
      1 / 2 * p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) :=
  (terms_le hd p n C hη0 hη hΛ hA).trans (rhs_lower p n)

end IsotropicDrift.Construction.UpdateStep7

end
