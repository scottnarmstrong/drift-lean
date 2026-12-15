/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scales.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Uniform entrance threshold

At a fixed scale the logarithm of the prefactor is at most quadratic in
the logarithm of the exponent. This yields a threshold independent of the
stage and of the initial exponent.
-/

public section

namespace IsotropicDrift.Scales

open Filter Asymptotics

variable {τ : ℝ} {m₀ : ℕ}

private theorem exponent_ten_le (hτ : 0 < τ) (hτmax : τ ≤ 1 / 128) (hm : 40 ≤ m₀)
    (n : ℕ) : (exponent τ m₀ (n + 10) : ℝ) ≤ 2 * exponent τ m₀ n := by
  have hm₀ : 0 < m₀ := by omega
  have hm₄₀ : (40 : ℝ) ≤ exponent τ m₀ n := by
    exact_mod_cast hm.trans (Nat.le_add_right _ _ |>.trans (base_add_le_exponent hτ hm₀ n))
  have ha : 1 ≤ 1 + τ / 2 := by linarith only [hτ]
  have ha' : 1 + τ / 2 ≤ (257 / 256 : ℝ) := by linarith only [hτmax]
  have hpow : (1 + τ / 2) ^ 10 ≤ (1.05 : ℝ) :=
    (pow_le_pow_left₀ (zero_le_one.trans ha) ha' 10).trans (by norm_num)
  have hpow' : (1 + τ / 2) ^ 9 ≤ (1.05 : ℝ) :=
    (pow_le_pow_right₀ ha (by decide : 9 ≤ 10)).trans hpow
  have h := (exponent_iterate (m₀ := m₀) hτ.le n 10 (by decide)).2
  norm_num at h
  have hmulg := mul_le_mul_of_nonneg_right hpow
    (Nat.cast_nonneg (exponent τ m₀ n) : (0 : ℝ) ≤ _)
  linarith only [h, hmulg, hpow', hm₄₀]

private theorem stage_le_log (hτ : 0 < τ) (hm : 0 < m₀) (n : ℕ) :
    (n : ℝ) ≤ Real.log (exponent τ m₀ n) / Real.log (1 + τ / 2) := by
  have ha : 1 < 1 + τ / 2 := by linarith only [hτ]
  have hm₁ : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm
  have hgeom : (1 + τ / 2) ^ n ≤ (exponent τ m₀ n : ℝ) := by
    cases n with
    | zero => simpa only [pow_zero, exponent] using hm₁
    | succ n =>
      calc
        _ ≤ (1 + τ / 2) ^ (n + 1) * (m₀ : ℝ) := le_mul_of_one_le_right (by positivity) hm₁
        _ ≤ _ := by
          have h := (exponent_iterate (m₀ := m₀) hτ.le 0 (n + 1) (Nat.succ_pos _)).1
          rw [Nat.zero_add] at h
          exact h
  have hlog := Real.log_le_log (by positivity) hgeom
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos ha)).2 hlog

private theorem log_rpow_radius (n : ℕ) (p : ℝ) :
    Real.log (radius τ m₀ n ^ p) = p * ((exponent τ m₀ n : ℝ) * Real.log 3) := by
  rw [Real.log_rpow (by unfold radius; positivity), radius, Real.log_pow]

private theorem log_prefactor_le (hτ : 0 < τ) (hτmax : τ ≤ 1 / 128) (hm : 40 ≤ m₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (n : ℕ) :
    Real.log (C₀ * (2 : ℝ) ^ (C₀ * ((n : ℝ) + 8) ^ 2) *
      (exponent τ m₀ (n + 10) : ℝ) ^ C₀) ≤
      Real.log C₀ + (C₀ * (Real.log (exponent τ m₀ n) / Real.log (1 + τ / 2) + 8) ^ 2) *
        Real.log 2 + C₀ * (Real.log 2 + Real.log (exponent τ m₀ n)) := by
  have hm₀ : 0 < m₀ := by omega
  have hp k : 0 < (exponent τ m₀ k : ℝ) := by
    exact_mod_cast hm₀.trans_le ((Nat.le_add_right _ _).trans (base_add_le_exponent hτ hm₀ k))
  have hCpos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hpn := hp (n + 10)
  have hstage := add_le_add_left (stage_le_log hτ hm₀ n) (8 : ℝ)
  have hsquare := pow_le_pow_left₀ (by positivity) hstage 2
  have hlog := Real.log_le_log (hp (n + 10)) (exponent_ten_le hτ hτmax hm n)
  rw [Real.log_mul (by norm_num) (hp n).ne'] at hlog
  have htwo : 0 < (2 : ℝ) ^ (C₀ * ((n : ℝ) + 8) ^ 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hlast := Real.rpow_pos_of_pos hpn C₀
  rw [Real.log_mul (mul_pos hCpos htwo).ne' hlast.ne', Real.log_mul hCpos.ne' htwo.ne',
    Real.log_rpow (by norm_num), Real.log_rpow hpn]
  exact add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare hCpos.le)
      (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))) _)
    (mul_le_mul_of_nonneg_left hlog hCpos.le)

private theorem log_majorant_littleO (C L : ℝ) :
    (fun x : ℝ => Real.log C + (C * (Real.log x / L + 8) ^ 2) * Real.log 2 +
      C * (Real.log 2 + Real.log x)) =o[atTop] id := by
  have hconst := isLittleO_const_id_atTop (Real.log C + C * 64 * Real.log 2 + C * Real.log 2)
  have hlin := Real.isLittleO_log_id_atTop.const_mul_left (C * (16 / L) * Real.log 2 + C)
  have hquad := (Real.isLittleO_pow_log_id_atTop (n := 2)).const_mul_left
    (C / L ^ 2 * Real.log 2)
  apply ((hconst.add hlin).add hquad).congr_left
  intro x
  ring

/-- Entrance (b). The threshold depends only on the growth parameter and the
two constants in the inequalities. -/
theorem entrance_b (τ : ℝ) (hτ : 0 < τ) (hτmax : τ ≤ 1 / 128)
    (C₀ κ : ℝ) (hC₀ : 1 ≤ C₀) (hκ : 0 < κ) (_hκmax : κ ≤ 1) :
    ∃ threshold : ℕ, ∀ m₀ : ℕ, threshold ≤ m₀ → ∀ n : ℕ,
      C₀ * (2 : ℝ) ^ (C₀ * ((n : ℝ) + 8) ^ 2) * (exponent τ m₀ (n + 10) : ℝ) ^ C₀ ≤
        radius τ m₀ n ^ κ ∧
      radius τ m₀ n ^ C₀ ≤ Real.exp (κ * (exponent τ m₀ n : ℝ) ^ 2) := by
  have hκlog : 0 < κ * Real.log 3 := mul_pos hκ (Real.log_pos (by norm_num))
  obtain ⟨t, ht⟩ := eventually_atTop.1
    ((log_majorant_littleO C₀ (Real.log (1 + τ / 2))).bound hκlog)
  let T : ℝ := max 40 (max t (C₀ * Real.log 3 / κ))
  refine ⟨⌈T⌉₊, ?_⟩
  intro m₀ hm n
  have hT : T ≤ (m₀ : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast hm)
  have h40 : (40 : ℝ) ≤ m₀ := (le_max_left _ _).trans hT
  have hm40 : 40 ≤ m₀ := by exact_mod_cast h40
  have hm₀ : 0 < m₀ := by omega
  have hbase : (m₀ : ℝ) ≤ exponent τ m₀ n := by
    exact_mod_cast (Nat.le_add_right _ _).trans (base_add_le_exponent hτ hm₀ n)
  have hn k : 0 < (exponent τ m₀ k : ℝ) := by
    exact_mod_cast hm₀.trans_le ((Nat.le_add_right _ _).trans (base_add_le_exponent hτ hm₀ k))
  constructor
  · have hpos : 0 < C₀ * (2 : ℝ) ^ (C₀ * ((n : ℝ) + 8) ^ 2) *
        (exponent τ m₀ (n + 10) : ℝ) ^ C₀ :=
      mul_pos (mul_pos (zero_lt_one.trans_le hC₀) (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.rpow_pos_of_pos (hn (n + 10)) _)
    apply (Real.log_le_log_iff hpos (by unfold radius; positivity)).mp
    rw [log_rpow_radius]
    have htn : t ≤ (exponent τ m₀ n : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hT.trans hbase)
    have hmajor := ht _ htn
    simp only [id_eq, Real.norm_eq_abs, abs_of_pos (hn n)] at hmajor
    exact (log_prefactor_le hτ hτmax hm40 hC₀ n).trans
      ((le_abs_self _).trans (by convert hmajor using 1; ring))
  · apply (Real.log_le_log_iff (by unfold radius; positivity) (Real.exp_pos _)).mp
    rw [Real.log_exp, log_rpow_radius]
    have hkn : C₀ * Real.log 3 / κ ≤ (exponent τ m₀ n : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hT.trans hbase)
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp hkn) (hn n).le
    convert hmul using 1 <;> ring

end IsotropicDrift.Scales
