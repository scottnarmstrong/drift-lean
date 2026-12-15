/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.BaseRows
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The size parameters of Section 11

`M = L^{1/n_sub} ε_n L^{-5/4}` (so `M_g = r^{δ₁} M`, Section 11) and the absorption of the depth factor
`Λ_n = C_d^{n+1}` and of `n`, `2^n` into the powers of `r` (Appendix A).
-/

@[expose] public section

namespace IsotropicDrift.Construction

open IsotropicDrift

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- `M = L^{1/n_sub} ε_n L^{-5/4}` (Section 11). -/
noncomputable def Mraw (S : ScaleParameters K α) (n : ℕ) : ℝ :=
  S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ))

theorem Mg_eq (p : ConstructionParams d) (n : ℕ) :
    Mg p n = p.S.r n ^ p.K.delta1 p.α * Mraw p.S n := rfl

end IsotropicDrift.Construction

namespace IsotropicDrift.ScaleParameters

open IsotropicDrift.Construction

variable {d : ℕ} (K : DimensionalConstants d) {α : ℝ}

private theorem r_pos (S : ScaleParameters K α) (n : ℕ) : 0 < S.r n := by unfold r; positivity

private theorem one_le_r (S : ScaleParameters K α) (n : ℕ) : 1 ≤ S.r n := by
  unfold r
  exact one_le_pow₀ (by norm_num)

/-- `0 < M ≤ ε_n ≤ r^{-τ}`, given `L ≥ 1`. -/
theorem Mraw_bounds (hd : 3 ≤ d) (S : ScaleParameters K α) (n : ℕ) (hL : 1 ≤ S.bigL n) :
    0 < Mraw S n ∧ Mraw S n ≤ S.r n ^ (-K.tau α) := by
  have hLpos : 0 < S.bigL n := lt_of_lt_of_le one_pos hL
  have hε : 0 < S.eps n := by unfold eps; have := r_pos K S n; positivity
  refine ⟨by unfold Mraw; positivity, ?_⟩
  have hn : (1 : ℝ) ≤ nSub d := by
    have : 1 ≤ nSub d := by unfold nSub; omega
    exact_mod_cast this
  have hexp : 1 / ((nSub d : ℝ)) + -(5 / 4 : ℝ) ≤ 0 := by
    have : 1 / (nSub d : ℝ) ≤ 1 := by rw [div_le_one (by linarith only [hn])]; exact hn
    linarith only [this]
  have hprod : S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.bigL n ^ (-(5 / 4 : ℝ)) ≤ 1 := by
    rw [← Real.rpow_add hLpos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hL hexp
  have hrt : 0 < S.r n ^ (-K.tau α) := Real.rpow_pos_of_pos (r_pos K S n) _
  calc Mraw S n = (S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.bigL n ^ (-(5 / 4 : ℝ))) * S.eps n := by
        unfold Mraw; ring
    _ ≤ 1 * S.eps n := mul_le_mul_of_nonneg_right hprod hε.le
    _ ≤ S.r n ^ (-K.tau α) := by
        unfold eps
        rw [one_mul]
        have : 0 < S.r n ^ (-K.tau α) := hrt
        linarith only [this]

theorem delta1_pos (hd : 3 ≤ d) (hα : 1 < α) : 0 < K.delta1 α := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [K.delta1_eq]
  have := K.tau_pos hα
  positivity

theorem delta1_le_tau (hd : 3 ≤ d) (hα : 1 < α) : K.delta1 α ≤ K.tau α / 100 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have := K.tau_pos hα
  rw [K.delta1_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [hd', this]

/-- The absorptions of `Λ_n = C_d^{n+1}` (`≤ r^{δ₁/10}`), of `n` and of `2^{n+5}` into powers of
`r` (Appendix A; Section 11). -/
theorem eventually_update_numeric (hd : 3 ≤ d) (hα : 1 < α) (Cd c : ℝ) (hc : 0 < c) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      1 ≤ S.bigL n ∧ Cd ^ (n + 1) ≤ S.r n ^ (K.delta1 α / 10) ∧
      Cd ^ (n + 1) * Mraw S n ≤ c * (2 : ℝ) ^ (-((n : ℝ) + 5)) ∧
      16 * (n : ℝ) * S.r n ^ (-K.tau α) ≤ 1 := by
  have hτ := K.tau_pos hα
  have hδ := delta1_pos K hd hα
  obtain ⟨M₁, h₁⟩ := eventually_sixty_le_bigL K hα
  obtain ⟨M₂, h₂⟩ := eventually_stage_pow_le_r_rpow K hα Cd (show 0 < K.delta1 α / 10 by positivity)
  obtain ⟨M₃, h₃⟩ := eventually_stage_pow_le_r_rpow K hα 2 (show 0 < K.tau α / 4 by positivity)
  obtain ⟨M₄, h₄⟩ := eventually_const_le_r_rpow K hα (16 / c) (show 0 < K.tau α / 2 by positivity)
  obtain ⟨M₅, h₅⟩ := eventually_const_le_r_rpow K hα 16 (show 0 < K.tau α / 4 by positivity)
  refine ⟨max M₁ (max M₂ (max M₃ (max M₄ M₅))), fun S hS n => ?_⟩
  have hm₁ : M₁ ≤ S.mBase := (le_max_left _ _).trans hS
  have hm₂ : M₂ ≤ S.mBase := ((le_max_left _ _).trans ((le_max_right _ _).trans hS))
  have hm₃ : M₃ ≤ S.mBase :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hS))
  have hm₄ : M₄ ≤ S.mBase :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hS)))
  have hm₅ : M₅ ≤ S.mBase :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hS)))
  have hL : 1 ≤ S.bigL n := by linarith only [(h₁ S hm₁ n).2]
  have hr := r_pos K S n
  have hr1 := one_le_r K S n
  have hΛ := h₂ S hm₂ n
  have h2n := h₃ S hm₃ n
  have hc4 := h₄ S hm₄ n
  have hc5 := h₅ S hm₅ n
  have hM := Mraw_bounds K hd S n hL
  refine ⟨hL, hΛ, ?_, ?_⟩
  · -- `Λ M ≤ r^{δ₁/10 - τ}` and `2^{n+5} ≤ 16 r^{τ/4}`
    have hpow : (2 : ℝ) ^ (-((n : ℝ) + 5)) = ((2 : ℝ) ^ (n + 5))⁻¹ := by
      rw [Real.rpow_neg (by norm_num)]
      congr 1
      rw [← Real.rpow_natCast]; push_cast; ring_nf
    have h2 : (2 : ℝ) ^ (n + 5) ≤ 16 * S.r n ^ (K.tau α / 4) := by
      calc (2 : ℝ) ^ (n + 5) = 16 * 2 ^ (n + 1) := by ring
        _ ≤ 16 * S.r n ^ (K.tau α / 4) := by gcongr
    have hΛM : Cd ^ (n + 1) * Mraw S n ≤ S.r n ^ (K.delta1 α / 10 + -K.tau α) := by
      rw [Real.rpow_add hr]
      exact mul_le_mul hΛ hM.2 hM.1.le (Real.rpow_nonneg hr.le _)
    have hexp : K.delta1 α / 10 + -K.tau α + K.tau α / 4 ≤ -(K.tau α / 2) := by
      have := delta1_le_tau K hd hα
      linarith only [this, hτ]
    have h3 : S.r n ^ (K.delta1 α / 10 + -K.tau α) * (16 * S.r n ^ (K.tau α / 4)) ≤ c := by
      have e1 : S.r n ^ (K.delta1 α / 10 + -K.tau α) * S.r n ^ (K.tau α / 4) ≤
          S.r n ^ (-(K.tau α / 2)) := by
        rw [← Real.rpow_add hr]
        exact Real.rpow_le_rpow_of_exponent_le hr1 hexp
      have e2 : S.r n ^ (-(K.tau α / 2)) = (S.r n ^ (K.tau α / 2))⁻¹ := Real.rpow_neg hr.le _
      have e3 : 16 / c ≤ S.r n ^ (K.tau α / 2) := hc4
      have e4 : 16 * (S.r n ^ (-(K.tau α / 2))) ≤ c := by
        rw [e2, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
        rw [div_le_iff₀ hc] at e3
        linarith only [e3]
      calc _ = 16 * (S.r n ^ (K.delta1 α / 10 + -K.tau α) * S.r n ^ (K.tau α / 4)) := by ring
        _ ≤ 16 * S.r n ^ (-(K.tau α / 2)) := by gcongr
        _ ≤ c := e4
    rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc Cd ^ (n + 1) * Mraw S n * (2 : ℝ) ^ (n + 5)
        ≤ S.r n ^ (K.delta1 α / 10 + -K.tau α) * (16 * S.r n ^ (K.tau α / 4)) := by
          gcongr
      _ ≤ c := h3
  · -- `16 n r^{-τ} ≤ 1`
    have hn : (n : ℝ) ≤ S.r n ^ (K.tau α / 4) := by
      have : (n : ℝ) ≤ 2 ^ (n + 1) := by
        have := Nat.lt_two_pow_self (n := n)
        exact_mod_cast (this.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)))
      exact this.trans h2n
    have e1 : 16 * (n : ℝ) ≤ S.r n ^ (K.tau α / 4) * S.r n ^ (K.tau α / 4) := by
      exact mul_le_mul hc5 hn (Nat.cast_nonneg n) (Real.rpow_nonneg hr.le _)
    have e2 : S.r n ^ (K.tau α / 4) * S.r n ^ (K.tau α / 4) = S.r n ^ (K.tau α / 2) := by
      rw [← Real.rpow_add hr]; ring_nf
    have e3 : S.r n ^ (-K.tau α) = (S.r n ^ K.tau α)⁻¹ := Real.rpow_neg hr.le _
    have e4 : S.r n ^ (K.tau α / 2) ≤ S.r n ^ K.tau α :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
    rw [e3, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hr _)]
    nlinarith only [e1, e2, e4]

end IsotropicDrift.ScaleParameters

end
