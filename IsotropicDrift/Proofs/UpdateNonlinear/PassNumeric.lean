/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBoundsA.Arith
import IsotropicDrift.Proofs.Excess.MarkedDistance
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.BaseRows
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The scale inequality behind the passing holes (Section 11)

`M ≥ c ε_n r^{-0.63τ}` in the form needed for a passing hole: for a constant `c` (depending on the
depth constant and on `d`) and the floor constant `C`,
`(2 + 2^{C(n+10)²}) · c · r^{-1.9τ} ε_n ≤ r^{-τ} M`, eventually in the base exponent.
-/

public section

namespace IsotropicDrift.ScaleParameters

open IsotropicDrift.Construction

variable {d : ℕ} (K : DimensionalConstants d) {α : ℝ}

/-- `ε_n` is `r^{-τ}` up to `10⁴`. -/
private theorem eps_eq (S : ScaleParameters K α) (n : ℕ) :
    S.eps n = S.r n ^ (-K.tau α) / 10 ^ 4 := rfl

/-- `M ≥ ε_n/9 · r^{-(13/8)τ}`, given `40 ≤ m_base` (`L ≤ 3 r^{τ/2}`, `L ≥ 1`). -/
theorem Mraw_lower (hα : 1 < α) (S : ScaleParameters K α) (n : ℕ) (hm : 40 ≤ S.mBase)
    (hL : 1 ≤ S.bigL n) :
    1 / 9 * S.eps n * S.r n ^ (-(5 / 8 : ℝ) * K.tau α) ≤ Mraw S n := by
  have hτ := K.tau_pos hα
  have hr : 0 < S.r n := by unfold r; positivity
  have hb := (radius_succ_bounds S hm n).2
  have hLpos : 0 < S.bigL n := lt_of_lt_of_le one_pos hL
  have hLle : S.bigL n ≤ 3 * S.r n ^ (K.tau α / 2) := by
    unfold bigL
    rw [div_le_iff₀ hr]
    linarith only [hb]
  have hε : 0 < S.eps n := by rw [eps_eq]; positivity
  have h1 : (1 : ℝ) ≤ S.bigL n ^ (1 / ((nSub d : ℕ) : ℝ)) := by
    apply Real.one_le_rpow hL
    positivity
  have h2 : (3 * S.r n ^ (K.tau α / 2)) ^ (-(5 / 4 : ℝ)) ≤ S.bigL n ^ (-(5 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hLpos hLle (by norm_num)
  have h3 : (3 * S.r n ^ (K.tau α / 2)) ^ (-(5 / 4 : ℝ)) =
      3 ^ (-(5 / 4 : ℝ)) * S.r n ^ (-(5 / 8 : ℝ) * K.tau α) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr.le]
    congr 2
    ring
  have h4 : (1 / 9 : ℝ) ≤ 3 ^ (-(5 / 4 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : (3 : ℝ) ^ (5 / 4 : ℝ) ≤ 3 ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h9 : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
    linarith only [this, h9]
  have h5 : 0 < S.r n ^ (-(5 / 8 : ℝ) * K.tau α) := by positivity
  unfold Mraw
  calc 1 / 9 * S.eps n * S.r n ^ (-(5 / 8 : ℝ) * K.tau α)
      ≤ 3 ^ (-(5 / 4 : ℝ)) * S.r n ^ (-(5 / 8 : ℝ) * K.tau α) * S.eps n := by
        have := mul_le_mul_of_nonneg_right h4 h5.le
        nlinarith only [this, hε]
    _ = (3 * S.r n ^ (K.tau α / 2)) ^ (-(5 / 4 : ℝ)) * S.eps n := by rw [h3]
    _ ≤ S.bigL n ^ (-(5 / 4 : ℝ)) * S.eps n := mul_le_mul_of_nonneg_right h2 hε.le
    _ ≤ S.bigL n ^ (1 / ((nSub d : ℕ) : ℝ)) * S.bigL n ^ (-(5 / 4 : ℝ)) * S.eps n := by
        have : 0 ≤ S.bigL n ^ (-(5 / 4 : ℝ)) * S.eps n := by positivity
        nlinarith only [h1, this]
    _ = S.bigL n ^ (1 / ((nSub d : ℕ) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ)) := by ring

/-- The absorption of a passing hole (Section 11), eventually in the base exponent. -/
theorem eventually_pass_numeric (hd : 3 ≤ d) (hα : 1 < α) {c : ℝ} (hc : 0 ≤ c) (C : ℝ) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      (2 + (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2)) * c * S.r n ^ (-(1.9 * K.tau α)) * S.eps n ≤
        S.r n ^ (-K.tau α) * Mraw S n ∧ S.r n ^ (-K.tau α) * Mraw S n < 1 := by
  have hτ := K.tau_pos hα
  obtain ⟨M₁, h₁⟩ := eventually_sixty_le_bigL K hα
  obtain ⟨M₂, h₂⟩ := eventually_two_rpow_stage_le_r_rpow K hα C (show 0 < K.tau α / 10 by positivity)
  obtain ⟨M₃, h₃⟩ := eventually_const_le_r_rpow K hα 2 (show 0 < K.tau α / 10 by positivity)
  obtain ⟨M₄, h₄⟩ := eventually_const_le_r_rpow K hα (18 * (c + 1)) (show 0 < K.tau α / 8 by positivity)
  refine ⟨max M₁ (max M₂ (max M₃ (max M₄ 40))), fun S hS n => ?_⟩
  have hm₁ : M₁ ≤ S.mBase := (le_max_left _ _).trans hS
  have hm₂ : M₂ ≤ S.mBase := (le_max_left _ _).trans ((le_max_right _ _).trans hS)
  have hm₃ : M₃ ≤ S.mBase :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hS))
  have hm₄ : M₄ ≤ S.mBase :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hS)))
  have hm40 : 40 ≤ S.mBase :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hS)))
  have hL : 1 ≤ S.bigL n := by linarith only [(h₁ S hm₁ n).2]
  have hr : 0 < S.r n := by unfold r; positivity
  have hr1 : 1 ≤ S.r n := by unfold r; exact one_le_pow₀ (by norm_num)
  have hpow := h₂ S hm₂ n
  have h2 := h₃ S hm₃ n
  have h18 := h₄ S hm₄ n
  have hlow := Mraw_lower K hα S n hm40 hL
  have hM := Mraw_bounds K hd S n hL
  have hε : 0 < S.eps n := by rw [eps_eq]; positivity
  have hX : 0 < S.r n ^ (K.tau α / 10) := by positivity
  have hY : 0 < S.r n ^ (-(1.9 * K.tau α)) := by positivity
  refine ⟨?_, ?_⟩
  · have hA : 2 + (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) ≤ 2 * S.r n ^ (K.tau α / 10) := by
      linarith only [hpow, h2]
    have hB : 18 * (c + 1) * (S.r n ^ (K.tau α / 10) * S.r n ^ (-(1.9 * K.tau α))) ≤
        S.r n ^ (-K.tau α) * S.r n ^ (-(5 / 8 : ℝ) * K.tau α) := by
      calc 18 * (c + 1) * (S.r n ^ (K.tau α / 10) * S.r n ^ (-(1.9 * K.tau α)))
          ≤ S.r n ^ (K.tau α / 8) * (S.r n ^ (K.tau α / 10) * S.r n ^ (-(1.9 * K.tau α))) :=
            mul_le_mul_of_nonneg_right h18 (by positivity)
        _ = S.r n ^ (K.tau α / 8 + K.tau α / 10 + -(1.9 * K.tau α)) := by
            rw [Real.rpow_add hr, Real.rpow_add hr]; ring
        _ ≤ S.r n ^ (-K.tau α + -(5 / 8 : ℝ) * K.tau α) :=
            Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
        _ = _ := by rw [Real.rpow_add hr]
    have hW : 0 ≤ S.r n ^ (-(5 / 8 : ℝ) * K.tau α) := by positivity
    calc (2 + (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2)) * c * S.r n ^ (-(1.9 * K.tau α)) * S.eps n
        ≤ (2 * S.r n ^ (K.tau α / 10)) * (c + 1) * S.r n ^ (-(1.9 * K.tau α)) * S.eps n := by
          have h1 : (2 + (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2)) * c ≤
              (2 * S.r n ^ (K.tau α / 10)) * (c + 1) :=
            mul_le_mul hA (by linarith only) hc (by positivity)
          gcongr
      _ = 2 / 18 * (18 * (c + 1) * (S.r n ^ (K.tau α / 10) * S.r n ^ (-(1.9 * K.tau α)))) *
            S.eps n := by ring
      _ ≤ 2 / 18 * (S.r n ^ (-K.tau α) * S.r n ^ (-(5 / 8 : ℝ) * K.tau α)) * S.eps n := by
          gcongr
      _ = S.r n ^ (-K.tau α) * (1 / 9 * S.eps n * S.r n ^ (-(5 / 8 : ℝ) * K.tau α)) := by ring
      _ ≤ S.r n ^ (-K.tau α) * Mraw S n :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  · have hrr : 1 < S.r n := by
      by_contra hcon
      have : S.r n = 1 := le_antisymm (not_lt.mp hcon) hr1
      rw [this, Real.one_rpow] at h2
      norm_num at h2
    calc S.r n ^ (-K.tau α) * Mraw S n ≤ S.r n ^ (-K.tau α) * S.r n ^ (-K.tau α) :=
          mul_le_mul_of_nonneg_left hM.2 (by positivity)
      _ = S.r n ^ (-K.tau α + -K.tau α) := (Real.rpow_add hr _ _).symm
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hrr (by linarith only [hτ])

end IsotropicDrift.ScaleParameters

end
