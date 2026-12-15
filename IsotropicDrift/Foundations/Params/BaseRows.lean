/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Elementary base-exponent thresholds

The base exponent is (m_{-2}), and the nonnegative stage index is (n).
-/

public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ} (K : DimensionalConstants d) {α : ℝ}

private theorem shifted_eq (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [mShifted, Scales.exponent, ih]

private theorem base_le_m (S : ScaleParameters K α) (n : ℕ) : S.mBase ≤ S.m n := by
  rw [m, shifted_eq K]
  exact (Nat.le_add_right _ _).trans
    (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (n + 2))

private theorem ratio_lower (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (n : ℕ) :
    S.r n ^ (K.tau α / 2) ≤ S.bigL n := by
  have ht := K.tau_pos S.one_lt_alpha
  have hi := ((Scales.entrance_a ht K.tau_bounds.1 hm).1 (n + 2)).1
  have hle := (Scales.exponent_strictMono ht S.one_le_mBase).monotone (Nat.le_succ (n + 2))
  rw [Scales.radius, Scales.scaleRatio, pow_sub₀ (3 : ℝ) (by norm_num) hle] at hi
  simpa only [r, m, shifted_eq K, bigL, div_eq_mul_inv] using hi

private theorem eventually_base_rpow (C : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → C ≤ ((3 : ℝ) ^ m) ^ s := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hlog := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.log (max 1 C) / (s * Real.log 3))
  refine ⟨M, fun m hm => (le_max_right 1 C).trans ?_⟩
  apply (Real.log_le_log_iff (zero_lt_one.trans_le (le_max_left _ _)) (by positivity)).mp
  rw [Real.log_rpow (by positivity), Real.log_pow]
  have hm' : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
  have h := (div_le_iff₀ (mul_pos hs hlog)).mp (hM.trans hm')
  linarith only [h]

/-- The minimum base radius and scale ratio in Appendix A. -/
theorem eventually_sixty_le_bigL (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      60 ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α / 2) ∧ 60 ≤ S.bigL n := by
  obtain ⟨M, H⟩ := eventually_base_rpow 60 (half_pos (K.tau_pos hα))
  refine ⟨max M 40, fun S hS n => ⟨H _ ((le_max_left _ _).trans hS), ?_⟩⟩
  calc
    _ ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α / 2) := H _ ((le_max_left _ _).trans hS)
    _ ≤ S.r n ^ (K.tau α / 2) := by
      apply Real.rpow_le_rpow (by positivity) _ (half_pos (K.tau_pos hα)).le
      exact pow_le_pow_right₀ (by norm_num) (base_le_m K S n)
    _ ≤ _ := ratio_lower K S ((le_max_right _ _).trans hS) n

/-- Tolerance ratio and factor (1/4) from Appendix A. -/
theorem eventually_eps_quarter (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      2 ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α ^ 2 / 4) ∧
      S.eps (n + 1) = S.bigL n ^ (-K.tau α) * S.eps n ∧
      S.eps (n + 1) ≤ S.eps n / 4 := by
  have ht := K.tau_pos hα
  obtain ⟨M, H⟩ := eventually_base_rpow 2 (show 0 < K.tau α ^ 2 / 4 by positivity)
  refine ⟨max M 40, fun S hm n => ?_⟩
  have hbase := H _ ((le_max_left _ _).trans hm)
  have hr (j : ℕ) : 0 < S.r j := by unfold r; positivity
  have hL : 0 < S.bigL n := div_pos (hr _) (hr _)
  have hratio := ratio_lower K S ((le_max_right _ _).trans hm) n
  have hb : 2 ≤ S.r n ^ (K.tau α ^ 2 / 4) :=
    hbase.trans (Real.rpow_le_rpow (by positivity)
      (pow_le_pow_right₀ (by norm_num) (base_le_m K S n)) (by positivity))
  have hfour : (4 : ℝ) ≤ S.bigL n ^ K.tau α := by
    calc
      _ = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (S.r n ^ (K.tau α ^ 2 / 4)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hb _
      _ = (S.r n ^ (K.tau α / 2)) ^ K.tau α := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hr n).le, ← Real.rpow_mul (hr n).le]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (hr n).le _) hratio ht.le
  have heq : S.eps (n + 1) = S.bigL n ^ (-K.tau α) * S.eps n := by
    rw [eps, eps, bigL, Real.div_rpow (hr _).le (hr _).le]
    have hne := (Real.rpow_pos_of_pos (hr n) (-K.tau α)).ne'
    field_simp
  refine ⟨hbase, heq, ?_⟩
  rw [heq, Real.rpow_neg hL.le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hfour)
    (div_nonneg (Real.rpow_nonneg (hr n).le _) (by norm_num))

/-- The scale ratio and initial tolerance conditions in Appendix A. -/
theorem eventually_contraction_scale (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      20 ≤ S.bigL n ^ (1 / 4 : ℝ) ∧ S.eps 0 ≤ K.cEff / 8 := by
  obtain ⟨M, H⟩ := eventually_const_le_bigL_rpow K hα 20 (show 0 < (1 / 4 : ℝ) by norm_num)
  obtain ⟨N, J⟩ := eventually_const_le_r_rpow K hα (8 / (10 ^ 4 * K.cEff)) (K.tau_pos hα)
  refine ⟨max M N, fun S hS n => ⟨H S ((le_max_left _ _).trans hS) n, ?_⟩⟩
  have h := J S ((le_max_right _ _).trans hS) 0
  have hr : 0 < S.r 0 := by unfold r; positivity
  have ht := Real.rpow_pos_of_pos hr (K.tau α)
  have he := K.cEff_pos
  rw [eps, Real.rpow_neg hr.le]
  have h' := (div_le_iff₀ (by positivity : 0 < 10 ^ 4 * K.cEff)).mp h
  rw [← one_div, div_div]
  apply (div_le_iff₀ (by positivity : 0 < S.r 0 ^ K.tau α * 10 ^ 4)).mpr
  nlinarith only [h']

/-- The substep scales in Appendix A and Section 11. -/
theorem eventually_substep_scales (hd : 3 ≤ d) (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      let s := fun ν : ℕ =>
        S.r n * (3 : ℝ) ^ (ν * (S.m (n + 1) - S.m n) / nSub d)
      3000 ≤ S.bigL n ^ (1 / (nSub d : ℝ)) ∧
      ∀ ν : ℕ, 1000 ≤ s (ν + 1) / s ν ∧
        (∑ μ ∈ Finset.range ν, s (μ + 1)) ≤ 1.1 * s ν := by
  have hτ := K.tau_pos hα
  have hdpos : 0 < nSub d := by unfold nSub; omega
  have hdpos' : (0 : ℝ) < (nSub d : ℕ) := by exact_mod_cast hdpos
  obtain ⟨M, H⟩ := eventually_const_le_bigL_rpow K hα 3000
    (one_div_pos.mpr hdpos')
  obtain ⟨N, hN⟩ := exists_nat_ge ((14 : ℝ) * nSub d / K.tau α)
  refine ⟨max M N, fun S hm n => ?_⟩
  have hmM : M ≤ S.mBase := (le_max_left _ _).trans hm
  have hmN : N ≤ S.mBase := (le_max_right _ _).trans hm
  let a := S.m (n + 1) - S.m n
  let s := fun ν : ℕ => S.r n * (3 : ℝ) ^ (ν * a / nSub d)
  have hstep : (1 + K.tau α / 2) * (S.m n : ℝ) ≤ S.m (n + 1) := by
    simp only [m, shifted_eq K]
    exact (Scales.exponent_step_bounds hτ.le (n + 2)).1
  have hmono : S.m n ≤ S.m (n + 1) := by
    simp only [m, shifted_eq K]
    exact (Scales.exponent_strictMono hτ S.one_le_mBase).monotone (by omega)
  have ha : (7 * nSub d : ℕ) ≤ a := by
    have hNm : (N : ℝ) ≤ S.m n := Nat.cast_le.mpr (hmN.trans (base_le_m K S n))
    have h := (div_le_iff₀ hτ).mp (hN.trans hNm)
    have h' : (7 : ℝ) * nSub d ≤ (a : ℝ) := by
      dsimp only [a]
      rw [Nat.cast_sub hmono]
      linarith only [h, hstep]
    exact_mod_cast h'
  have hs (ν : ℕ) : 0 < s ν := by dsimp [s, r]; positivity
  have hratio (ν : ℕ) : 1000 * s ν ≤ s (ν + 1) := by
    have h : ν * a / nSub d + 7 ≤ (ν + 1) * a / nSub d := by
      apply (Nat.le_div_iff_mul_le hdpos).mpr
      rw [Nat.add_mul, Nat.succ_mul ν a]
      exact add_le_add (Nat.div_mul_le_self _ _) ha
    calc
      _ ≤ 2187 * s ν := mul_le_mul_of_nonneg_right (by norm_num) (hs ν).le
      _ = S.r n * (3 : ℝ) ^ (ν * a / nSub d + 7) := by
        dsimp only [s]
        rw [pow_add]
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h)
        (by unfold r; positivity)
  have hsum (ν : ℕ) : (∑ μ ∈ Finset.range ν, s (μ + 1)) ≤ 1.1 * s ν := by
    induction ν with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.1) (hs 0).le
    | succ ν ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, hratio ν, (hs ν).le]
  exact ⟨H S hmM n, fun ν => ⟨(le_div_iff₀ (hs ν)).mpr (hratio ν), hsum ν⟩⟩

/-- The update scale condition in Appendix A. -/
theorem eventually_update_scale (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      288 ≤ S.bigL n ^ (0.45 - 1.7 * K.tau α) :=
  eventually_const_le_bigL_rpow K hα _ (by linarith only [K.tau_bounds (α := α) |>.1])

/-- The exponential factor in Appendix A. -/
theorem eventually_upsilon_power (hd : 3 ≤ d) (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ _n : ℕ,
      4 ≤ S.r 0 ^ (K.delta1 α / 100) ∧
      (2 : ℝ) ^ (K.upsilon α + 1) ≤ S.r 0 ^ ((K.upsilon α : ℝ) * K.delta1 α / 100) := by
  have ht := K.tau_pos hα
  have hδ : 0 < K.delta1 α := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [K.delta1_eq]
    positivity
  have hU : 1 ≤ K.upsilon α := by
    have h := K.upsilon_bounds hd hα
    dsimp only at h
    by_contra! hc
    have hz : K.upsilon α = 0 := by omega
    have hpos : 0 < (10 : ℝ) ^ 5 * (65 : ℝ) ^ d := by positivity
    have hp := h.1
    simp only [hz, Nat.cast_zero, zero_mul] at hp
    exact (not_le_of_gt hpos) hp
  obtain ⟨M, H⟩ := eventually_const_le_r_rpow K hα 4 (show 0 < K.delta1 α / 100 by positivity)
  refine ⟨M, fun S hS _ => ⟨H S hS 0, ?_⟩⟩
  calc
    _ ≤ (2 : ℝ) ^ (2 * K.upsilon α) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (4 : ℝ) ^ K.upsilon α := by rw [pow_mul]; norm_num
    _ ≤ (S.r 0 ^ (K.delta1 α / 100)) ^ K.upsilon α :=
      pow_le_pow_left₀ (by norm_num) (H S hS 0) _
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by unfold r; positivity)]
      congr 1
      ring

/-- The mark-weight logarithmic threshold in Appendix A. -/
theorem eventually_mark_log (A' : ℝ) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ _n : ℕ,
      64 * (67 : ℝ) ^ d * A' * (1 + 2 / K.tau α) /
        ((K.upsilon α : ℝ) * K.delta1 α) ≤ Real.log (S.r 0) := by
  let B := 64 * (67 : ℝ) ^ d * A' * (1 + 2 / K.tau α) / ((K.upsilon α : ℝ) * K.delta1 α)
  have hlog := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_ge (B / Real.log 3)
  refine ⟨M, fun S hm _ => ?_⟩
  rw [r, Real.log_pow]
  exact (div_le_iff₀ hlog).mp (hM.trans (by exact_mod_cast hm.trans (base_le_m K S 0)))

end IsotropicDrift.ScaleParameters

end
