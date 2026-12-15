/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.ContractionStep.Stopping

/-!
# Scale facts for the concentration step of p.update

Positivity of the substep scales and depths `d_ν`, the range `D_ν` of the cell masses
(Section 11) with `r_n ≤ D_ν` and `D_ν / s_ν ≤ C N_{n+8}`, and the smallness of the cell side
`H = r_{n-1}` against the substep scales at a large base scale.
-/

public section

namespace IsotropicDrift.UpdateConcentration

open IsotropicDrift.Construction

variable {d : ℕ} (p : ConstructionParams d)

theorem rShifted_pos (i : ℕ) : 0 < p.rShifted i := by
  unfold ConstructionParams.rShifted
  positivity

theorem radius_pos (n : ℕ) : 0 < p.S.r n := by
  unfold ScaleParameters.r
  positivity

theorem substepScale_pos (n ν : ℕ) : 0 < substepScale p n ν :=
  mul_pos (radius_pos p n) (pow_pos (by norm_num) _)

theorem radius_le_substepScale (n ν : ℕ) : p.S.r n ≤ substepScale p n ν :=
  le_mul_of_one_le_right (radius_pos p n).le (one_le_pow₀ (by norm_num))

theorem substepScale_zero (n : ℕ) : substepScale p n 0 = p.S.r n := by
  simp only [substepScale, zero_mul, Nat.zero_div, pow_zero, mul_one]

theorem substepRatio_pos (n ν : ℕ) : 0 < substepRatio p n ν :=
  div_pos (substepScale_pos p n _) (substepScale_pos p n _)

theorem substepD_pos (n ν : ℕ) : 0 < substepD p n ν := by
  induction ν with
  | zero =>
    have hr := radius_pos p n
    have hL : 0 < p.S.bigL n := div_pos (radius_pos p (n + 1)) hr
    have he : 0 < p.S.eps n := div_pos (Real.rpow_pos_of_pos hr _) (by norm_num)
    exact mul_pos (mul_pos two_pos he) (Real.rpow_pos_of_pos hL _)
  | succ ν ih =>
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (radius_pos p n) _)
      (Real.rpow_pos_of_pos (substepRatio_pos p n ν) _)) ih

/-- The range side `D_ν` of the cell masses (Section 11): `D_0 = (2⌈3 C₁ N_{n+8}⌉ + 1) r_n`
and `D_ν = 65 s_ν` for `ν ≥ 1`. -/
@[expose] noncomputable def updateRange (C₁ : ℝ) (n ν : ℕ) : ℝ :=
  if ν = 0 then (2 * (⌈3 * C₁ * (p.S.capN (n + 8) : ℝ)⌉₊ : ℝ) + 1) * p.S.r n
  else 65 * substepScale p n ν

/-- `D_ν ≥ s_ν`. -/
theorem substepScale_le_updateRange (C₁ : ℝ) (n ν : ℕ) :
    substepScale p n ν ≤ updateRange p C₁ n ν := by
  unfold updateRange
  split_ifs with h
  · subst h
    rw [substepScale_zero]
    refine le_mul_of_one_le_left (radius_pos p n).le ?_
    have h₀ : (0 : ℝ) ≤ (⌈3 * C₁ * (p.S.capN (n + 8) : ℝ)⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith only [h₀]
  · linarith only [substepScale_pos p n ν]

/-- The independence gap `3^{m_n} < 1.6 D_ν` (Section 11, "`1.6 D_ν > r` apart"). -/
theorem three_pow_lt_updateRange (C₁ : ℝ) (n ν : ℕ) :
    (3 : ℝ) ^ p.S.m n < 1.6 * updateRange p C₁ n ν := by
  have h := (radius_le_substepScale p n ν).trans (substepScale_le_updateRange p C₁ n ν)
  have hr := radius_pos p n
  change p.S.r n < _
  linarith only [h, hr]

/-- `D_ν / s_ν ≤ C N_{n+8}` (Section 11). -/
theorem updateRange_div_le (hd : 3 ≤ d) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (n ν : ℕ) :
    updateRange p C₁ n ν / substepScale p n ν ≤
      max 65 (6 * C₁ + 3) * (p.S.capN (n + 8) : ℝ) := by
  have hN : (1 : ℝ) ≤ (p.S.capN (n + 8) : ℝ) :=
    Nat.one_le_cast.mpr (Construction.capN_pos hd p.S _)
  rw [div_le_iff₀ (substepScale_pos p n ν)]
  unfold updateRange
  split_ifs with h
  · subst h
    rw [substepScale_zero]
    refine mul_le_mul_of_nonneg_right ?_ (radius_pos p n).le
    have hc := (Nat.ceil_lt_add_one (a := 3 * C₁ * (p.S.capN (n + 8) : ℝ))
      (mul_nonneg (mul_nonneg (by norm_num) hC₁) (Nat.cast_nonneg _))).le
    have hm := mul_le_mul_of_nonneg_right (le_max_right (65 : ℝ) (6 * C₁ + 3))
      (zero_le_one.trans hN)
    linarith only [hc, hm, hN]
  · refine mul_le_mul_of_nonneg_right ?_ (substepScale_pos p n ν).le
    exact (le_max_left _ _).trans (le_mul_of_one_le_right
      (le_trans (by norm_num) (le_max_left _ _)) hN)

/-- At a large base scale `2 √d r_{n-1} ≤ s_ν` for every stage and substep: the cells of side
`H = r_{n-1}` are small against the substep scales. -/
theorem eventually_cell_scale (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ p : ConstructionParams d, p.K = K → p.α = α → mbar ≤ p.S.mBase →
      ∀ n ν : ℕ, 2 * Real.sqrt d * p.rShifted (n + 1) ≤ substepScale p n ν := by
  have hτ := K.tau_pos hα
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * Real.sqrt d / K.tau α)
  refine ⟨M, fun p hK hpα hm n ν => ?_⟩
  subst hK hpα
  have hbase (j : ℕ) : p.S.mBase ≤ p.S.mShifted j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      refine ih.trans ?_
      rw [ScaleParameters.mShifted]
      have h : (p.S.mShifted j : ℝ) ≤ (1 + p.K.tau p.α / 2) * p.S.mShifted j :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hτ])
      exact_mod_cast h.trans (Nat.le_ceil _)
  have hstep : (1 + p.K.tau p.α / 2) * (p.S.mShifted (n + 1) : ℝ) ≤
      p.S.mShifted (n + 2) := by
    rw [ScaleParameters.mShifted]
    exact Nat.le_ceil _
  have hle : p.S.mShifted (n + 1) ≤ p.S.mShifted (n + 2) := by
    have h : (p.S.mShifted (n + 1) : ℝ) ≤
        (1 + p.K.tau p.α / 2) * p.S.mShifted (n + 1) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hτ])
    exact_mod_cast h.trans hstep
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have hkr : 2 * Real.sqrt d ≤ (k : ℝ) := by
    have h₁ : 4 * Real.sqrt d / p.K.tau p.α ≤ (p.S.mShifted (n + 1) : ℝ) :=
      hM.trans (Nat.cast_le.mpr (hm.trans (hbase _)))
    rw [div_le_iff₀ hτ] at h₁
    have h₂ : (p.S.mShifted (n + 2) : ℝ) = p.S.mShifted (n + 1) + k := by exact_mod_cast hk
    linarith only [h₁, h₂, hstep]
  have hk3 : (k : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le
  refine le_trans ?_ (radius_le_substepScale p n ν)
  change 2 * Real.sqrt d * (3 : ℝ) ^ p.S.mShifted (n + 1) ≤ (3 : ℝ) ^ p.S.mShifted (n + 2)
  rw [hk, pow_add, mul_comm ((3 : ℝ) ^ p.S.mShifted (n + 1))]
  exact mul_le_mul_of_nonneg_right (hkr.trans hk3) (by positivity)

end IsotropicDrift.UpdateConcentration

end
