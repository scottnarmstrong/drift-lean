/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Limits of the mean density and conductivity

The deterministic part of Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open Filter Set
open scoped Topology

private theorem geometric_increments (a u : ℕ → ℝ)
    (hstep : ∀ n, a (n + 1) ≤ a n / 2)
    (hu : ∀ n, |u (n + 1) - u n| ≤ a n) :
    ∃ v, Tendsto u atTop (𝓝 v) ∧ ∀ n, |u n - v| ≤ 2 * a n := by
  have hgeom (n j : ℕ) : a (n + j) ≤ (2 * a n) / 2 / 2 ^ j := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ, pow_succ, ← div_div]
      exact (hstep (n + j)).trans (div_le_div_of_nonneg_right ih (by norm_num))
  have hd (n j : ℕ) : dist (u (n + j)) (u (n + (j + 1))) ≤
      (2 * a n) / 2 / 2 ^ j := by
    rw [dist_comm, Real.dist_eq, Nat.add_succ]
    exact (hu (n + j)).trans (hgeom n j)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric_two (by simpa only [zero_add] using hd 0))
  refine ⟨v, hv, fun n => ?_⟩
  have hl : Tendsto (fun j => u (n + j)) atTop (𝓝 v) :=
    hv.comp (tendsto_atTop_mono (fun j => Nat.le_add_left j n) tendsto_id)
  simpa only [Nat.add_zero, Real.dist_eq] using dist_le_of_le_geometric_two_of_tendsto₀ (hd n) hl

private theorem shifted_eq {d : ℕ} {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (n : ℕ) :
    S.mShifted n = Scales.exponent (K.tau α) S.mBase n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]

/-- The limits and ratio estimates of Section 15.
Inputs are the mean increment (Section 15), the contraction increment
(Section 4, proved at Section 10), and the H3 interval (Section 3).
The two base-radius inequalities are from Appendix A. -/
theorem density_limits {d : ℕ} {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (hd : 3 ≤ d)
    (hbase : 2 ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α ^ 2 / 4))
    (hsixty : 60 ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α / 2))
    (ρ σ : ℕ → ℝ) (hzero : ρ 0 = 1)
    (hρ : ∀ k, |ρ (k + 1) - ρ k| ≤ S.r k ^ (K.delta1 α - K.tau α))
    (hσ : ∀ k, |Real.log (σ (k + 1) / σ k)| ≤ 4 * S.eps k)
    (hinterval : ∀ n, σ n ∈ Icc (1 - 2 * K.cEff) (1 + 2 * K.cEff)) :
    ∃ ρbar σbar : ℝ,
      Tendsto ρ atTop (𝓝 ρbar) ∧ Tendsto σ atTop (𝓝 σbar) ∧
      (∀ n, ρ n ∈ Icc (1 / 2 : ℝ) 2) ∧
      ρbar ∈ Icc (1 / 2 : ℝ) 2 ∧ σbar ∈ Icc (1 / 2 : ℝ) 2 ∧
      σbar / ρbar ∈ Icc (1 / 4 : ℝ) 4 ∧
      ∀ n, |ρ n - ρbar| ≤ 2 * S.r n ^ (K.delta1 α - K.tau α) ∧
        |Real.log (σ n / σbar)| ≤ 8 * S.eps n := by
  let τ := K.tau α
  let s := τ - K.delta1 α
  have ht : 0 < τ := K.tau_pos S.one_lt_alpha
  have hs : τ / 2 ≤ s := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hd'' : (2 : ℝ) ≤ 2000 * d := by linarith only [hd']
    dsimp only [s, τ]
    rw [K.delta1_eq]
    have h := div_le_div_of_nonneg_left ht.le (by norm_num : (0 : ℝ) < 2) hd''
    linarith only [h]
  have hr (n : ℕ) : 0 < S.r n := by unfold ScaleParameters.r; positivity
  have hbase_r (n : ℕ) : (3 : ℝ) ^ S.mBase ≤ S.r n := by
    apply pow_le_pow_right₀ (by norm_num)
    rw [ScaleParameters.m, shifted_eq]
    exact (Nat.le_add_right _ _).trans (Scales.base_add_le_exponent ht S.one_le_mBase _)
  have hmono : Monotone S.r := by
    intro i j hij
    simpa only [ScaleParameters.r, ScaleParameters.m, shifted_eq, Scales.radius] using
      (Scales.radius_strictMono ht S.one_le_mBase).monotone (Nat.add_le_add_right hij 2)
  have hr1 (n : ℕ) : 1 ≤ S.r n := (one_le_pow₀ (by norm_num)).trans (hbase_r n)
  have hL (n : ℕ) : S.r n ^ (τ / 2) * S.r n ≤ S.r (n + 1) := by
    have hi := (Scales.exponent_step_bounds (m₀ := S.mBase) ht.le (n + 2)).1
    simp only [ScaleParameters.r, ScaleParameters.m, shifted_eq, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hi]
  have hdecay (b : ℝ) (hb : τ / 2 ≤ b) (n : ℕ) :
      S.r (n + 1) ^ (-b) ≤ S.r n ^ (-b) / 2 := by
    have hpow : 2 ≤ (S.r n ^ (τ / 2)) ^ b := calc
      _ ≤ S.r n ^ (τ ^ 2 / 4) :=
        hbase.trans (Real.rpow_le_rpow (by positivity) (hbase_r n) (by positivity))
      _ ≤ _ := by
        rw [← Real.rpow_mul (hr n).le]
        apply Real.rpow_le_rpow_of_exponent_le (hr1 n)
        convert mul_le_mul_of_nonneg_left hb (half_pos ht).le using 1
        ring
    have hl := Real.rpow_le_rpow_of_nonpos (mul_pos (Real.rpow_pos_of_pos (hr n) _) (hr n))
      (hL n) (show -b ≤ 0 by linarith only [ht, hb])
    rw [Real.mul_rpow (Real.rpow_nonneg (hr n).le _) (hr n).le,
      Real.rpow_neg (Real.rpow_nonneg (hr n).le _), div_eq_inv_mul] at *
    exact hl.trans (mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hpow)
      (Real.rpow_nonneg (hr n).le _))
  obtain ⟨ρbar, hρlim, hρerr⟩ := geometric_increments (fun n => S.r n ^ (-s)) ρ (hdecay s hs)
    (fun k => by simpa only [s, neg_sub] using hρ k)
  have hσint n : σ n ∈ Icc (1 / 2 : ℝ) 2 :=
    ⟨by linarith only [(hinterval n).1, K.cEff_le],
      by linarith only [(hinterval n).2, K.cEff_le]⟩
  have hσpos n : 0 < σ n := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hσint n).1
  have hlog k : |Real.log (σ (k + 1)) - Real.log (σ k)| ≤ 4 * S.eps k := by
    rw [← Real.log_div (hσpos _).ne' (hσpos _).ne']
    exact hσ k
  obtain ⟨ℓ, hℓ, hℓerr⟩ := geometric_increments (fun n => 4 * S.eps n) (Real.log ∘ σ) (fun n => by
    unfold ScaleParameters.eps
    calc
      _ ≤ 4 * (S.r n ^ (-τ) / 2 / 10 ^ 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (hdecay τ (half_le_self ht.le) n) (by norm_num)) (by norm_num)
      _ = _ := by ring) hlog
  have hσlim : Tendsto σ atTop (𝓝 (Real.exp ℓ)) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hℓ).congr ?_
    exact fun n => Real.exp_log (hσpos n)
  have hρsmall : 2 * S.r 0 ^ (-s) ≤ 1 / 4 := by
    have h := hsixty.trans (Real.rpow_le_rpow (by positivity) (hbase_r 0) (half_pos ht).le)
    have h' := h.trans (Real.rpow_le_rpow_of_exponent_le (hr1 0) hs)
    rw [Real.rpow_neg (hr 0).le]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h') (by norm_num)).trans (by norm_num)
  have hρbar : ρbar ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    have h := abs_le.mp ((hρerr 0).trans hρsmall)
    rw [hzero] at h
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  have hρrange n : ρ n ∈ Icc (1 / 2 : ℝ) 2 := by
    have h := abs_le.mp (calc
      |ρ n - ρbar| ≤ 2 * S.r n ^ (-s) := hρerr n
      _ ≤ 2 * S.r 0 ^ (-s) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hr 0) (hmono (Nat.zero_le n))
          (by linarith only [hs, ht])) (by norm_num)
      _ ≤ 1 / 4 := hρsmall)
    exact ⟨by linarith only [h.1, hρbar.1], by linarith only [h.2, hρbar.2]⟩
  have hρbar' : ρbar ∈ Icc (1 / 2 : ℝ) 2 :=
    isClosed_Icc.mem_of_tendsto hρlim (Eventually.of_forall hρrange)
  have hσbar : Real.exp ℓ ∈ Icc (1 / 2 : ℝ) 2 :=
    isClosed_Icc.mem_of_tendsto hσlim (Eventually.of_forall hσint)
  have hp : 0 < ρbar := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hρbar'.1
  refine ⟨ρbar, Real.exp ℓ, hρlim, hσlim, hρrange, hρbar', hσbar, ⟨?_, ?_⟩, ?_⟩
  · exact (le_div_iff₀ hp).2 (by linarith only [hρbar'.2, hσbar.1])
  · exact (div_le_iff₀ hp).2 (by linarith only [hρbar'.1, hσbar.2])
  · intro n
    constructor
    · simpa only [s, neg_sub] using hρerr n
    · rw [Real.log_div (hσpos _).ne' (Real.exp_pos _).ne', Real.log_exp]
      exact (hℓerr n).trans_eq (by ring)

end IsotropicDrift.CoverProb
