/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.Excess
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
import IsotropicDrift.Foundations.Params.Exponents

/-! # Scale arithmetic in the stage-zero excess estimate -/

public section

namespace IsotropicDrift.StageZero

private theorem exists_pow_rpow_ge (B p : ℝ) (hp : 0 < p) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → B ≤ ((3 : ℝ) ^ n) ^ p := by
  have h₃ : (1 : ℝ) < 3 := by norm_num
  have he := Real.one_lt_rpow h₃ hp
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt B he
  refine ⟨M, fun n hn => hM.le.trans ?_⟩
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (n : ℝ) p,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  exact pow_le_pow_right₀ he.le hn

/-- The estimate at Section 10, using the instance of
t.contraction (Section 4) at m = floor(m_j/2) and m' = m₀.
X is the expectation at scale m and σ is the reference scalar at m'. -/
theorem mean_excess_le_quarter {d : ℕ} (K : DimensionalConstants d)
    (C : ℝ) (hC : 0 ≤ C) {α : ℝ} (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ (mj : ℕ), mbar ≤ mj → ∀ (X : Mat2 d) (σ ε : ℝ),
      matrixExcess X σ ≤ C * (3 : ℝ) ^ (-K.gammaA * ((mj / 2 : ℕ) : ℝ)) * Real.sqrt K.c0 →
      (1 / 10 ^ 4 : ℝ) * ((3 : ℝ) ^ mj) ^ (-K.tau α) ≤ ε →
      matrixExcess X σ ≤ ε / 4 := by
  let τ := K.tau α
  have hτ := K.tau_pos hα
  have hγ : 4 * τ ≤ K.gammaA := by
    have h := (min_le_right (1 / 16 : ℝ) (min ((α - 1) / 16) (K.gammaA / 4))).trans
      (min_le_right ((α - 1) / 16) (K.gammaA / 4))
    change τ ≤ K.gammaA / 4 at h
    linarith only [h]
  obtain ⟨M, hM⟩ := exists_pow_rpow_ge (4 * 10 ^ 4 * (3 * C * Real.sqrt K.c0)) τ hτ
  refine ⟨M, ?_⟩
  intro mj hm X σ ε hcontr hε
  let r : ℝ := 3 ^ mj
  have hr : 0 < r := by dsimp [r]; positivity
  have hj : (mj : ℝ) ≤ 2 * ((mj / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show mj ≤ 2 * (mj / 2) + 1 by omega)
  have hsmall : 2 * τ ≤ 1 := by
    have ht := K.tau_bounds (α := α) |>.1
    change τ ≤ 1 / 128 at ht
    linarith only [ht]
  have hslope := mul_le_mul_of_nonneg_right hγ (show (0 : ℝ) ≤ ((mj / 2 : ℕ) : ℝ) by positivity)
  have hfloor := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2 * τ by positivity)
  have he : -K.gammaA * ((mj / 2 : ℕ) : ℝ) ≤ 1 + (mj : ℝ) * (-2 * τ) := by
    linarith only [hslope, hfloor, hsmall]
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one,
    Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3)] at hpow
  have hcontr' : matrixExcess X σ ≤ (3 * C * Real.sqrt K.c0) * r ^ (-2 * τ) := by
    calc
      _ ≤ _ := hcontr
      _ ≤ C * (3 * r ^ (-2 * τ)) * Real.sqrt K.c0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hscale : (3 * C * Real.sqrt K.c0) * r ^ (-2 * τ) ≤
      ((1 / 10 ^ 4 : ℝ) * r ^ (-τ)) / 4 := by
    have hh := hM mj hm
    change 4 * 10 ^ 4 * (3 * C * Real.sqrt K.c0) ≤ r ^ τ at hh
    have h1 := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hr.le (-2 * τ))
    rw [← Real.rpow_add hr, show τ + -2 * τ = -τ by ring] at h1
    linarith only [h1]
  exact hcontr'.trans (hscale.trans (div_le_div_of_nonneg_right hε (by norm_num)))

/-- The common cardinality of a residue class meets the lower bound in
Section 10. N is K/3, with K = 3^(m_j - floor(m_j/2)). -/
theorem class_card_lower (d mj : ℕ) :
    (3 : ℝ) ^ (-(d : ℝ)) * ((3 : ℝ) ^ mj) ^ ((d : ℝ) / 2) ≤
      ((3 : ℝ) ^ (mj - mj / 2 - 1)) ^ d := by
  have hm : (mj : ℝ) / 2 ≤ (mj - mj / 2 - 1 : ℕ) + 1 := by
    have h : mj ≤ 2 * ((mj - mj / 2 - 1) + 1) := by omega
    have hh : (mj : ℝ) ≤ 2 * (((mj - mj / 2 - 1 : ℕ) : ℝ) + 1) := by exact_mod_cast h
    linarith only [hh]
  have hd := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) d)
  have hExp : -(d : ℝ) + (mj : ℝ) * ((d : ℝ) / 2) ≤
      ((mj - mj / 2 - 1 : ℕ) : ℝ) * d := by linarith only [hd]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hExp
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3),
    Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast] at h
  exact h

/-- Absorb the class tail exponent as in Section 10.
The lower bound for the base exponent depends only on the dimension. -/
theorem class_exponent_lower (d : ℕ) (hd : 3 ≤ d) :
    ∃ M : ℕ, ∀ (K : DimensionalConstants d) (α : ℝ) (mBase mj : ℕ),
      M ≤ mBase → mBase ≤ mj → ∀ ε : ℝ,
      (1 / 10 ^ 4 : ℝ) * ((3 : ℝ) ^ mj) ^ (-K.tau α) ≤ ε →
      2 * ((3 : ℝ) ^ mBase) ^ (1 / 2 : ℝ) ≤
        (3 : ℝ) ^ (-(d : ℝ)) * ((3 : ℝ) ^ mj) ^ ((d : ℝ) / 2) *
          (ε / (16 * d)) ^ 2 / (72 * K.c0) := by
  let A : ℝ := (1 / 10 ^ 4) / (16 * d)
  let D : ℝ := (3 : ℝ) ^ (-(d : ℝ))
  let c : ℝ := D * A ^ 2 / (72 * (1 / 10 ^ 10))
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith only [hd']
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨M, hM⟩ := exists_pow_rpow_ge (2 / c) (1 / 2) (by norm_num)
  refine ⟨M, ?_⟩
  intro K α mBase mj hbase hj ε hε
  let b : ℝ := 3 ^ mBase
  let r : ℝ := 3 ^ mj
  let τ := K.tau α
  have hb : 0 < b := by dsimp [b]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hbr : b ≤ r := pow_le_pow_right₀ (by norm_num) hj
  have hbound : 2 * b ^ (1 / 2 : ℝ) ≤ c * b := by
    have h := (div_le_iff₀ hc).mp (hM mBase hbase)
    change 2 ≤ b ^ (1 / 2 : ℝ) * c at h
    have h' := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hb.le (1 / 2))
    rwa [mul_right_comm, ← Real.rpow_add hb, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.rpow_one, mul_comm b c] at h'
  have hτ := K.tau_bounds (α := α) |>.1
  change τ ≤ 1 / 128 at hτ
  have hpower : r ≤ r ^ ((d : ℝ) / 2 - 2 * τ) :=
    Real.self_le_rpow_of_one_le hr1 (by linarith only [hτ, hd'])
  have hs : A * r ^ (-τ) ≤ ε / (16 * d) := by
    simpa only [A, div_mul_eq_mul_div] using
      div_le_div_of_nonneg_right hε (show 0 ≤ 16 * (d : ℝ) by positivity)
  have hsq := pow_le_pow_left₀ (mul_nonneg hA.le (Real.rpow_nonneg hr.le _)) hs 2
  rw [mul_pow, ← Real.rpow_mul_natCast hr.le,
    show -τ * ((2 : ℕ) : ℝ) = -2 * τ by push_cast; ring] at hsq
  have hnum : D * A ^ 2 * r ^ ((d : ℝ) / 2 - 2 * τ) ≤
      D * r ^ ((d : ℝ) / 2) * (ε / (16 * d)) ^ 2 := by
    rw [sub_eq_add_neg, Real.rpow_add hr, show -(2 * τ) = -2 * τ by ring]
    calc
      _ = (D * r ^ ((d : ℝ) / 2)) * (A ^ 2 * r ^ (-2 * τ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq
        (mul_nonneg hD.le (Real.rpow_nonneg hr.le _))
  calc
    _ ≤ c * b := hbound
    _ ≤ c * r := mul_le_mul_of_nonneg_left hbr hc.le
    _ ≤ c * r ^ ((d : ℝ) / 2 - 2 * τ) := mul_le_mul_of_nonneg_left hpower hc.le
    _ = (D * A ^ 2 * r ^ ((d : ℝ) / 2 - 2 * τ)) / (72 * (1 / 10 ^ 10)) := by
      simp only [c, div_mul_eq_mul_div]
    _ ≤ (D * r ^ ((d : ℝ) / 2) * (ε / (16 * d)) ^ 2) / (72 * (1 / 10 ^ 10)) :=
      div_le_div_of_nonneg_right hnum (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) K.c0_pos)
      (mul_le_mul_of_nonneg_left K.c0_le (by norm_num))

end IsotropicDrift.StageZero
