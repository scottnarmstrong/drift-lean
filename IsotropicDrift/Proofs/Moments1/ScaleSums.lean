/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IsotropicDrift.Frozen.Defs.ScaleParametersM
import IsotropicDrift.Foundations.Scales.Basic
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Excess.StageScales
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Scale sums of the last-hit argument (Section 14)

`∑_{s ≥ 0} r_s^{-x} ≤ 2 · 3^{-x}` for `x ≥ 1` (`r_s ≥ 3^{s+1}`), and the two scale inequalities
`exp (2 ∑ r_s^{-Υδ₁/2}) ≤ 1 + 10⁻³` and `∑_b 2^Υ r_s^{Υδ₁/8} (2 r_s^{-Υδ₁/2})^{7/16} (1 + 10⁻³) ≤ 1/2`
from `Υ δ₁ ≥ 120` and `2^{Υ+1} ≤ r_0^{Υδ₁/100}`.
-/

public section

open Finset

namespace IsotropicDrift

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

theorem scale_r_ge_pow (n : ℕ) : (3 : ℝ) ^ (n + 1) ≤ S.r n := by
  have hm : n + 1 ≤ S.m n := by
    simp only [ScaleParameters.m, Construction.mShifted_eq_exponent]
    have := Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (n + 2)
    have := S.one_le_mBase
    omega
  exact pow_le_pow_right₀ (by norm_num) hm

private theorem three_rpow_neg_pow {x : ℝ} (n : ℕ) :
    ((3 : ℝ) ^ n) ^ (-x) = ((3 : ℝ) ^ (-x)) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

theorem sum_scale_rpow_neg_le {x : ℝ} (hx : 1 ≤ x) (N : ℕ) :
    ∑ s ∈ range N, S.r s ^ (-x) ≤ 2 * (3 : ℝ) ^ (-x) := by
  set b : ℝ := (3 : ℝ) ^ (-x) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 / 3 := by
    rw [hb]
    calc (3 : ℝ) ^ (-x) ≤ (3 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx])
      _ = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
  have hterm : ∀ s, S.r s ^ (-x) ≤ b * b ^ s := by
    intro s
    have hr0 : 0 < (3 : ℝ) ^ (s + 1) := by positivity
    calc S.r s ^ (-x) ≤ ((3 : ℝ) ^ (s + 1)) ^ (-x) :=
          Real.rpow_le_rpow_of_nonpos hr0 (scale_r_ge_pow S s) (by linarith only [hx])
      _ = b * b ^ s := by rw [three_rpow_neg_pow, pow_succ, mul_comm]
  have hgeo : Summable (fun s : ℕ => b ^ s) := summable_geometric_of_lt_one hb0.le (by linarith only [hb1])
  calc ∑ s ∈ range N, S.r s ^ (-x) ≤ ∑ s ∈ range N, b * b ^ s := sum_le_sum fun s _ => hterm s
    _ = b * ∑ s ∈ range N, b ^ s := by rw [mul_sum]
    _ ≤ b * ∑' s, b ^ s := by
        gcongr
        exact hgeo.sum_le_tsum _ (fun _ _ => by positivity)
    _ = b * (1 - b)⁻¹ := by rw [tsum_geometric_of_lt_one hb0.le (by linarith only [hb1])]
    _ ≤ 2 * b := by
        have : (1 - b)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith only [hb1]) (by norm_num)]
          linarith only [hb1]
        nlinarith only [this, hb0]

/-- A shifted index set: `∑_{j=9}^t f(j - 9) = ∑_{s < t + 1 - 9} f s`. -/
theorem sum_Icc_nine_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (t : ℕ) :
    ∑ j ∈ Icc 9 t, f (j - 9) = ∑ s ∈ range (t + 1 - 9), f s := by
  refine sum_nbij' (fun j => j - 9) (fun s => s + 9) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Icc, mem_range] at hj ⊢
    omega
  · intro s hs
    simp only [mem_Icc, mem_range] at hs ⊢
    omega
  · intro j hj
    simp only [mem_Icc] at hj
    omega
  · intro s _
    omega
  · intro j _
    rfl

theorem scale_r_one_le (n : ℕ) : 1 ≤ S.r n :=
  (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)).trans (scale_r_ge_pow S n)

/-- `Υ δ₁ ≥ 120` (from `Υ δ₁ ≥ Υ δ ≥ 4·10⁵ d`, Appendix A). -/
theorem upsilon_delta1_ge_120 (hd : 3 ≤ d) (hα : 1 < α) :
    120 ≤ (K.upsilon α : ℝ) * K.delta1 α := by
  have h := K.upsilon_bounds hd hα
  dsimp only at h
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := h.2.1
  have h2 := h.2.2.1
  nlinarith only [h1, h2, hd3]

end IsotropicDrift

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem three_rpow_neg_le {x : ℝ} (hx : 10 ≤ x) : (3 : ℝ) ^ (-x) ≤ 1 / 3 ^ 10 := by
  calc (3 : ℝ) ^ (-x) ≤ (3 : ℝ) ^ (-(10 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx])
    _ = 1 / 3 ^ 10 := by
        rw [Real.rpow_neg (by norm_num), one_div]
        norm_num

/-- (Section 14) `exp (2 ∑_{j=9}^t r_{j-9}^{-Υδ₁/2}) ≤ 1 + 10⁻³`, from `Υ δ₁ ≥ 120`. -/
theorem moments_scale_small {p : ConstructionParams d} (h120 : 120 ≤ (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α)
    (t : ℕ) :
    Real.exp (∑ j ∈ Icc 9 t, 2 * p.S.r (j - 9) ^
      (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))) ≤ 1 + 1 / 1000 := by
  set x := (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2 with hx
  have hx10 : 10 ≤ x := by rw [hx]; linarith only [h120]
  have hsum : ∑ j ∈ Icc 9 t, 2 * p.S.r (j - 9) ^ (-x) ≤ 4 * (1 / 3 ^ 10) := by
    rw [sum_Icc_nine_shift (fun s => 2 * p.S.r s ^ (-x)), ← mul_sum]
    have := sum_scale_rpow_neg_le p.S (by linarith only [hx10]) (t + 1 - 9)
    have h3 := three_rpow_neg_le hx10
    linarith only [this, h3]
  have hnn : 0 ≤ ∑ j ∈ Icc 9 t, 2 * p.S.r (j - 9) ^ (-x) :=
    sum_nonneg fun j _ => by
      have : 0 < p.S.r (j - 9) := by have := scale_r_one_le p.S (j - 9); linarith only [this]
      positivity
  set y := ∑ j ∈ Icc 9 t, 2 * p.S.r (j - 9) ^ (-x) with hy
  have hy1 : y < 1 := by linarith only [hsum]
  have := Real.exp_bound_div_one_sub_of_interval hnn hy1
  refine this.trans ?_
  rw [div_le_iff₀ (by linarith only [hy1])]
  norm_num at hsum ⊢
  nlinarith only [hsum, hnn]

/-- (Section 14) the hit terms sum to at most `1/2`, from `Υ δ₁ ≥ 120` and `2^{Υ+1} ≤ r_0^{Υδ₁/100}`. -/
theorem moments_scale_sum {p : ConstructionParams d}
    (h120 : 120 ≤ (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α)
    (hR1 : (2 : ℝ) ^ (p.K.upsilon p.α + 1) ≤
      p.S.r 0 ^ ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 100)) (t : ℕ) :
    ∑ k ∈ Icc 9 t, (2 : ℝ) ^ (p.K.upsilon p.α : ℝ) *
        p.S.r (k - 9) ^ ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8) *
        (2 * p.S.r (k - 9) ^ (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))) ^ (7 / 16 : ℝ) *
        (1 + 1 / 1000) ≤ 1 / 2 := by
  set Υ : ℝ := (p.K.upsilon p.α : ℝ) with hΥ
  set a : ℝ := Υ * p.K.delta1 p.α with ha
  have hterm : ∀ s : ℕ, (2 : ℝ) ^ Υ * p.S.r s ^ (a / 8) * (2 * p.S.r s ^ (-(a / 2))) ^ (7 / 16 : ℝ) *
      (1 + 1 / 1000) ≤ p.S.r s ^ (-(a / 12)) := by
    intro s
    have hr1 := scale_r_one_le p.S s
    have hr0 : 0 < p.S.r s := by linarith only [hr1]
    have hmono : p.S.r 0 ≤ p.S.r s := scale_r_mono p.S (Nat.zero_le s)
    have hrpos : 0 ≤ p.S.r s ^ (-(a / 2)) := Real.rpow_nonneg hr0.le _
    have h2 : (2 : ℝ) ^ (7 / 16 : ℝ) ≤ 3 / 2 := by
      calc (2 : ℝ) ^ (7 / 16 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
        _ ≤ 3 / 2 := by
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
    have hconst : (2 : ℝ) ^ Υ * ((2 : ℝ) ^ (7 / 16 : ℝ) * (1 + 1 / 1000)) ≤
        p.S.r s ^ (a / 100) := by
      have h2Υ : (0 : ℝ) ≤ 2 ^ Υ := by positivity
      calc (2 : ℝ) ^ Υ * ((2 : ℝ) ^ (7 / 16 : ℝ) * (1 + 1 / 1000)) ≤ 2 ^ Υ * 2 := by
            apply mul_le_mul_of_nonneg_left _ h2Υ
            have : (0 : ℝ) ≤ (2 : ℝ) ^ (7 / 16 : ℝ) := by positivity
            nlinarith only [h2, this]
        _ = (2 : ℝ) ^ (p.K.upsilon p.α + 1) := by
            rw [hΥ, pow_succ, ← Real.rpow_natCast]
        _ ≤ p.S.r 0 ^ (a / 100) := hR1
        _ ≤ p.S.r s ^ (a / 100) := Real.rpow_le_rpow (by linarith only [scale_r_one_le p.S 0]) hmono
            (by have : 0 ≤ a := by linarith only [h120]
                positivity)
    have hexp : p.S.r s ^ (a / 8) * ((p.S.r s ^ (-(a / 2))) ^ (7 / 16 : ℝ)) =
        p.S.r s ^ (a / 8 - a / 2 * (7 / 16)) := by
      rw [← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
      congr 1
      ring
    calc (2 : ℝ) ^ Υ * p.S.r s ^ (a / 8) * (2 * p.S.r s ^ (-(a / 2))) ^ (7 / 16 : ℝ) * (1 + 1 / 1000)
        = (2 ^ Υ * ((2 : ℝ) ^ (7 / 16 : ℝ) * (1 + 1 / 1000))) *
            (p.S.r s ^ (a / 8) * ((p.S.r s ^ (-(a / 2))) ^ (7 / 16 : ℝ))) := by
          rw [Real.mul_rpow (by norm_num) hrpos]
          ring
      _ ≤ p.S.r s ^ (a / 100) * p.S.r s ^ (a / 8 - a / 2 * (7 / 16)) := by
          rw [hexp]
          gcongr
      _ = p.S.r s ^ (a / 100 + (a / 8 - a / 2 * (7 / 16))) := (Real.rpow_add hr0 _ _).symm
      _ ≤ p.S.r s ^ (-(a / 12)) := by
          apply Real.rpow_le_rpow_of_exponent_le hr1
          have : 0 ≤ a := by linarith only [h120]
          linarith only [this]
  rw [sum_Icc_nine_shift (fun s => (2 : ℝ) ^ Υ * p.S.r s ^ (a / 8) *
    (2 * p.S.r s ^ (-(a / 2))) ^ (7 / 16 : ℝ) * (1 + 1 / 1000))]
  calc _ ≤ ∑ s ∈ range (t + 1 - 9), p.S.r s ^ (-(a / 12)) := sum_le_sum fun s _ => hterm s
    _ ≤ 2 * (3 : ℝ) ^ (-(a / 12)) := sum_scale_rpow_neg_le p.S (by linarith only [h120]) _
    _ ≤ 2 * (1 / 3 ^ 10) := by
        have := three_rpow_neg_le (x := a / 12) (by linarith only [h120])
        linarith only [this]
    _ ≤ 1 / 2 := by norm_num

end IsotropicDrift.Construction

end
