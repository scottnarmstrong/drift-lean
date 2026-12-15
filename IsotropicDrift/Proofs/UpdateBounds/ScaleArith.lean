/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Scales.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Absorbing constants and the polynomial `(1 + n)` into the substep scale (Section 11)

At a large base scale, `Q (1 + n) r_n^{2δ₁} r_n ≤ s_{ν+1}` for every `n` and `ν`: `s_{ν+1} ≥
r_n 3^{⌊(m_{n+1} - m_n)/n_sub⌋}` and `m_{n+1} - m_n ≥ τ m_n / 2`, while `2δ₁ = τ/(100 n_sub)`
and `m_n ≥ m₋₂ + n`.
-/

public section

open Real

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `Q (1 + n) ≤ 3^{c (m + n)}` for `m` large. -/
theorem exists_poly_absorb {c : ℝ} (hc : 0 < c) (Q : ℝ) :
    ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → Q * (1 + (n : ℝ)) ≤ (3 : ℝ) ^ (c * ((m : ℝ) + n)) := by
  have h3 : (1 : ℝ) < 3 := by norm_num
  have ha : 0 < c * Real.log 3 := mul_pos hc (Real.log_pos h3)
  set a := c * Real.log 3 with ha_def
  set K0 := max 1 (1 / a) with hK0
  have hK0pos : 0 < K0 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hpoly : ∀ n : ℕ, 1 + (n : ℝ) ≤ K0 * (3 : ℝ) ^ (c * (n : ℝ)) := by
    intro n
    have hexp : (3 : ℝ) ^ (c * (n : ℝ)) = Real.exp (a * n) := by
      rw [Real.rpow_def_of_pos (by norm_num), ha_def]
      congr 1
      ring
    rw [hexp]
    have h1 : 1 + a * n ≤ Real.exp (a * n) := by linarith only [Real.add_one_le_exp (a * n)]
    have h2 : 1 + (n : ℝ) ≤ K0 * (1 + a * n) := by
      rcases le_total 1 (1 / a) with h | h
      · rw [hK0, max_eq_right h]
        have : 1 / a * (1 + a * n) = 1 / a + n := by field_simp
        rw [this]
        linarith only [h]
      · rw [hK0, max_eq_left h]
        have : (1 / a) ≤ 1 := h
        have ha1 : 1 ≤ a := by
          rw [div_le_one ha] at this
          exact this
        nlinarith only [ha1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 hK0pos.le)
  refine ⟨⌈Real.logb 3 (|Q| * K0 + 1) / c⌉₊, fun m n hm => ?_⟩
  have hm' : Real.logb 3 (|Q| * K0 + 1) / c ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hpos : 0 < |Q| * K0 + 1 := by positivity
  have hbig : |Q| * K0 + 1 ≤ (3 : ℝ) ^ (c * (m : ℝ)) := by
    have : Real.logb 3 (|Q| * K0 + 1) ≤ c * m := by
      rw [div_le_iff₀ hc] at hm'
      linarith only [hm']
    calc |Q| * K0 + 1 = (3 : ℝ) ^ (Real.logb 3 (|Q| * K0 + 1)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ ≤ (3 : ℝ) ^ (c * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le h3.le this
  calc Q * (1 + (n : ℝ)) ≤ |Q| * (1 + (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self Q) (by positivity)
    _ ≤ |Q| * (K0 * (3 : ℝ) ^ (c * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hpoly n) (abs_nonneg Q)
    _ = (|Q| * K0) * (3 : ℝ) ^ (c * (n : ℝ)) := by ring
    _ ≤ (3 : ℝ) ^ (c * (m : ℝ)) * (3 : ℝ) ^ (c * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hbig]) (by positivity)
    _ = (3 : ℝ) ^ (c * ((m : ℝ) + n)) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring

/-- **Scale absorption** (Section 11): at a large base scale, `Q (1 + n) r_n^{2δ₁} r_n ≤ s_{ν+1}`
for all `n`, `ν`. -/
theorem substep_absorb (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) (Q : ℝ) :
    ∃ M : ℕ, ∀ (S : ScaleParameters K α), M ≤ S.mBase → ∀ (E : ExtraConstants d) (η Lam : ℝ)
      (n ν : ℕ),
      Q * (1 + (n : ℝ)) * S.r n ^ (2 * K.delta1 α) * S.r n ≤
        substepScale (⟨K, E, α, S, η, Lam⟩ : ConstructionParams d) n (ν + 1) := by
  have hτ : 0 < K.tau α := hierarchy_tau_pos hα
  have hnS : (0 : ℝ) < nSub d := by unfold nSub; positivity
  set c := 49 * K.tau α / (100 * nSub d) with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨M, hM⟩ := exists_poly_absorb hcpos (3 * Q)
  refine ⟨M, fun S hS E η Lam n ν => ?_⟩
  have hm : S.mBase + n ≤ S.m n := by
    unfold ScaleParameters.m
    rw [mShifted_eq_exponent]
    exact (Scales.base_add_le_exponent hτ S.one_le_mBase (n + 2)).trans' (by omega)
  have hstep : (1 + K.tau α / 2) * (S.m n : ℝ) ≤ S.m (n + 1) := by
    have h := (Scales.exponent_step_bounds (m₀ := S.mBase) hτ.le (n + 2)).1
    simpa only [ScaleParameters.m, mShifted_eq_exponent, Nat.add_assoc] using h
  have hmono : S.m n ≤ S.m (n + 1) := by
    have hle : (S.m n : ℝ) ≤ S.m (n + 1) := by
      refine le_trans ?_ hstep
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hτ])
    exact_mod_cast hle
  set Δ := S.m (n + 1) - S.m n with hΔ
  have hΔreal : (Δ : ℝ) = (S.m (n + 1) : ℝ) - S.m n := by
    rw [hΔ, Nat.cast_sub hmono]
  have hΔlow : K.tau α / 2 * (S.m n : ℝ) ≤ Δ := by
    rw [hΔreal]
    linarith only [hstep]
  set e := (ν + 1) * Δ / nSub d with he_def
  have he1 : Δ / nSub d ≤ e := Nat.div_le_div_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos ν))
  have he2 : (Δ : ℝ) / nSub d - 1 ≤ ((Δ / nSub d : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one ((Δ : ℝ) / nSub d)
    rw [Nat.floor_div_eq_div (K := ℝ)] at this
    linarith only [this]
  have he3 : (K.tau α / 2 * (S.m n : ℝ)) / nSub d - 1 ≤ (e : ℝ) := by
    have h1 : (K.tau α / 2 * (S.m n : ℝ)) / nSub d ≤ (Δ : ℝ) / nSub d :=
      div_le_div_of_nonneg_right hΔlow hnS.le
    have h2 : ((Δ / nSub d : ℕ) : ℝ) ≤ e := by exact_mod_cast he1
    linarith only [h1, he2, h2]
  have h2d : 2 * K.delta1 α = K.tau α / (100 * nSub d) := by
    unfold DimensionalConstants.delta1
    field_simp
    ring
  have hexp : c + 2 * K.delta1 α = (K.tau α / 2) / nSub d := by
    rw [h2d, hc]
    field_simp
    ring
  have hr : S.r n = (3 : ℝ) ^ (S.m n : ℝ) := by
    unfold ScaleParameters.r
    rw [Real.rpow_natCast]
  have hrpow : S.r n ^ (2 * K.delta1 α) = (3 : ℝ) ^ ((S.m n : ℝ) * (2 * K.delta1 α)) := by
    rw [hr, ← Real.rpow_mul (by norm_num)]
  have hmain : 3 * Q * (1 + (n : ℝ)) ≤ (3 : ℝ) ^ (c * (S.m n : ℝ)) := by
    refine (hM S.mBase n hS).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have : ((S.mBase : ℝ) + n) ≤ S.m n := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left this hcpos.le
  have h3e : (3 : ℝ) ^ (((K.tau α / 2 * (S.m n : ℝ)) / nSub d) - 1) ≤ (3 : ℝ) ^ (e : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he3
  have hsplit : (3 : ℝ) ^ (((K.tau α / 2 * (S.m n : ℝ)) / nSub d) - 1) =
      (3 : ℝ) ^ (c * (S.m n : ℝ)) * (3 : ℝ) ^ ((S.m n : ℝ) * (2 * K.delta1 α)) / 3 := by
    rw [← Real.rpow_add (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one]
    congr 2
    calc (K.tau α / 2 * (S.m n : ℝ)) / nSub d = ((K.tau α / 2) / nSub d) * (S.m n : ℝ) := by ring
      _ = (c + 2 * K.delta1 α) * (S.m n : ℝ) := by rw [hexp]
      _ = _ := by ring
  have hpos : 0 < (3 : ℝ) ^ ((S.m n : ℝ) * (2 * K.delta1 α)) := by positivity
  unfold substepScale
  show Q * (1 + (n : ℝ)) * S.r n ^ (2 * K.delta1 α) * S.r n ≤ S.r n * (3 : ℝ) ^ e
  rw [hrpow]
  have hrpos : 0 < S.r n := by unfold ScaleParameters.r; positivity
  rw [mul_comm (S.r n)]
  refine mul_le_mul_of_nonneg_right ?_ hrpos.le
  calc Q * (1 + (n : ℝ)) * (3 : ℝ) ^ ((S.m n : ℝ) * (2 * K.delta1 α))
      = (3 * Q * (1 + (n : ℝ))) * (3 : ℝ) ^ ((S.m n : ℝ) * (2 * K.delta1 α)) / 3 := by ring
    _ ≤ (3 : ℝ) ^ (c * (S.m n : ℝ)) * (3 : ℝ) ^ ((S.m n : ℝ) * (2 * K.delta1 α)) / 3 := by
        gcongr
    _ = (3 : ℝ) ^ (((K.tau α / 2 * (S.m n : ℝ)) / nSub d) - 1) := hsplit.symm
    _ ≤ (3 : ℝ) ^ e := h3e


end IsotropicDrift.Construction

end
