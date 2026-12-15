/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The geometric radius iteration of Section 8 -/

public section

namespace IsotropicDrift.GoodLambda

open Filter
open scoped ENNReal Topology

private theorem sequence_bound (F : ℕ → ℝ≥0∞) {B D : ℝ≥0∞} (hB : B ≠ ⊤)
    (hcap : ∀ n, F n ≤ B) (hstep : ∀ n, F n ≤ (1 / 2 : ℝ≥0∞) * F (n + 1) + D) :
    F 0 ≤ 2 * D := by
  let a : ℝ≥0∞ := 1 / 2
  have ha : a * 2 = 1 := by
    dsimp [a]
    rw [ENNReal.div_eq_inv_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hind (k : ℕ) (n : ℕ) : F n ≤ a ^ k * B + 2 * D := by
    induction k generalizing n with
    | zero => simpa only [pow_zero, one_mul] using (hcap n).trans (le_add_right le_rfl)
    | succ k ih =>
      calc
        F n ≤ a * F (n + 1) + D := hstep n
        _ ≤ a * (a ^ k * B + 2 * D) + D :=
          add_le_add_left (mul_le_mul_right (ih (n + 1)) a) D
        _ = a ^ (k + 1) * B + 2 * D := by
          rw [mul_add, ← mul_assoc, ← pow_succ', ← mul_assoc a 2, ha, one_mul,
            add_assoc, ← two_mul]
  have ht : Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [a])
  have hlim : Tendsto (fun n : ℕ => a ^ n * B + 2 * D) atTop (𝓝 (2 * D)) := by
    have h := (ENNReal.continuous_mul_const hB).continuousAt.tendsto.comp ht
    simpa only [Function.comp_def, zero_mul, zero_add] using h.add tendsto_const_nhds
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => hind n 0)

private theorem doubled_error_sequence (J : ℕ → ℝ≥0∞) {B D : ℝ≥0∞} (hB : B ≠ ⊤)
    (hcap : ∀ n, J n ≤ B)
    (hstep : ∀ n, J n ≤ (1 / 4 : ℝ≥0∞) * J (n + 1) + 2 ^ n * D) :
    J 0 ≤ 2 * D := by
  let F := fun n => ((2 : ℝ≥0∞) ^ n)⁻¹ * J n
  have hpos (n : ℕ) : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have htop (n : ℕ) : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hinv (n : ℕ) : ((2 : ℝ≥0∞) ^ n)⁻¹ ≤ 1 := by
    rw [← inv_one, ENNReal.inv_le_inv]
    exact one_le_pow₀ (by norm_num)
  have hF (n : ℕ) : F n ≤ B := by
    have h := mul_le_mul' (hinv n) (hcap n)
    simpa only [one_mul] using h
  have hFstep (n : ℕ) : F n ≤ (1 / 2 : ℝ≥0∞) * F (n + 1) + D := by
    apply (mul_le_mul_right (hstep n) (((2 : ℝ≥0∞) ^ n)⁻¹)).trans_eq
    dsimp [F]
    rw [mul_add, ← mul_assoc _ (2 ^ n) D, ENNReal.inv_mul_cancel (hpos n) (htop n),
      one_mul, pow_succ, ENNReal.mul_inv (Or.inl (hpos n)) (Or.inr (by norm_num))]
    have hnum : (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * 2⁻¹ := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, mul_one,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]
      norm_num
    rw [hnum]
    ac_rfl
  simpa only [F, pow_zero, inv_one, one_mul] using sequence_bound F hB hF hFstep

/-- Geometric hole filling with a finite uniform cap.
The threshold error grows like the inverse radius gap to the power `k`,
as in Section 8. -/
theorem hole_filling_gradient (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C ≠ ⊤ ∧
    ∀ (I : ℝ → ℝ≥0∞) (B D E : ℝ≥0∞), B ≠ ⊤ →
      (∀ s : ℝ, 3 / 2 ≤ s → s < 2 → I s ≤ B) →
      (∀ s t : ℝ, 3 / 2 ≤ s → s < t → t ≤ 2 →
        I s ≤ (1 / 4 : ℝ≥0∞) * I t +
          (ENNReal.ofReal ((t - s)⁻¹ ^ k) * D + E)) →
      I (3 / 2) ≤ C * (D + E) := by
  let mu := (1 / 2 : ℝ) ^ (1 / (k : ℝ))
  have hm0 : 0 < mu := Real.rpow_pos_of_pos (by norm_num) _
  have hmk : mu ^ k = 1 / 2 := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2), div_mul_cancel₀ _ hk',
      Real.rpow_one]
  have hm1 : mu < 1 := by
    by_contra! h
    have hh := one_le_pow₀ h (n := k)
    rw [hmk] at hh
    norm_num at hh
  let b := (1 / 2 : ℝ) * (1 - mu)
  have hb : 0 < b := mul_pos (by norm_num) (sub_pos.mpr hm1)
  let K := ENNReal.ofReal (b⁻¹ ^ k)
  refine ⟨2 * max 1 K, ?_, ENNReal.mul_ne_top (by norm_num)
    (max_lt_iff.mpr ⟨by norm_num, ENNReal.ofReal_lt_top⟩).ne, ?_⟩
  · calc
      1 ≤ (2 : ℝ≥0∞) * 1 := by norm_num
      _ ≤ _ := mul_le_mul_right (le_max_left _ _) _
  intro I B D E hB hc hs
  let s := fun n : ℕ => 2 - (1 / 2 : ℝ) * mu ^ n
  have hleft (n : ℕ) : 3 / 2 ≤ s n := by
    have h := pow_le_one₀ hm0.le hm1.le (n := n)
    dsimp [s]
    linarith only [h]
  have hright (n : ℕ) : s n < 2 := by
    dsimp [s]
    linarith only [pow_pos hm0 n]
  have hgap (n : ℕ) : s (n + 1) - s n = b * mu ^ n := by
    dsimp [s, b]
    rw [pow_succ]
    ring
  have hs0 : s 0 = 3 / 2 := by norm_num [s]
  rw [← hs0]
  have hseq : I (s 0) ≤ 2 * (K * D + E) := by
    apply doubled_error_sequence (fun n => I (s n)) hB (fun n => hc _ (hleft n) (hright n))
    intro n
    have hlt : s n < s (n + 1) := sub_pos.mp (by rw [hgap]; exact mul_pos hb (pow_pos hm0 n))
    have hco : ENNReal.ofReal ((s (n + 1) - s n)⁻¹ ^ k) = 2 ^ n * K := by
      have hmu : ((mu ^ n)⁻¹) ^ k = (2 : ℝ) ^ n := by
        rw [inv_pow (mu ^ n) k, pow_right_comm mu n k, hmk, ← inv_pow]
        norm_num
      rw [hgap, mul_inv, mul_pow, hmu,
        ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hb.le) k)]
      change K * ENNReal.ofReal ((2 : ℝ) ^ n) = _
      rw [ENNReal.ofReal_pow (by norm_num), show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, mul_comm]
    refine (hs _ _ (hleft n) hlt (hright (n + 1)).le).trans ?_
    rw [hco, mul_add, mul_assoc]
    have hp : (1 : ℝ≥0∞) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    exact add_le_add_right (add_le_add_right (by
      simpa only [one_mul] using mul_le_mul_left hp E) _) _
  refine hseq.trans ?_
  rw [mul_assoc, mul_add (max 1 K)]
  exact mul_le_mul_right (add_le_add (mul_le_mul_left (le_max_right _ _) D)
    (by simpa only [one_mul] using mul_le_mul_left (le_max_left 1 K) E)) _

end IsotropicDrift.GoodLambda
