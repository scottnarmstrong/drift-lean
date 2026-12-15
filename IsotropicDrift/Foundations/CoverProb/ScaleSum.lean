/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The two geometric sums across the stage scales

The small- and large-radius estimates in Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open Finset

private theorem small_radius_sum {r : ℕ → ℝ} {L b : ℝ}
    (hr : ∀ k, 0 < r k) (hg : ∀ k, 3 * r k ≤ r (k + 1))
    (hL : 0 < L) (hb : 0 < b) (n : ℕ) :
    (∑ k ∈ range n, if r k ≤ L then r k ^ b else 0) ≤ L ^ b / (1 - (3 : ℝ) ^ (-b)) := by
  let v := (3 : ℝ) ^ (-b)
  have hv : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hb)
  have hv₀ : 0 ≤ v := Real.rpow_nonneg (by norm_num) _
  have hv' : 0 < 1 - v := sub_pos.mpr hv
  have hm : Monotone r := monotone_nat_of_le_succ fun k =>
    (le_mul_of_one_le_left (hr k).le (by norm_num : (1 : ℝ) ≤ 3)).trans (hg k)
  have hf (k : ℕ) : r k ^ b ≤ v * r (k + 1) ^ b := by
    have h := Real.rpow_le_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (hr k).le) (hg k) hb.le
    rw [Real.mul_rpow (by norm_num) (hr k).le] at h
    dsimp [v]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), inv_mul_eq_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).2 (by rwa [mul_comm])
  have hind (k : ℕ) :
      (∑ j ∈ range (k + 1), if r j ≤ L then r j ^ b else 0) ≤
        (min L (r k)) ^ b / (1 - v) := by
    induction k with
    | zero =>
      rw [sum_range_one]
      by_cases h : r 0 ≤ L
      · rw [ite_eq_left h, min_eq_right h, le_div_iff₀ hv']
        have hh := mul_nonneg (Real.rpow_nonneg (hr 0).le b) hv₀
        linarith only [hh]
      · rw [ite_eq_right h]
        exact div_nonneg (Real.rpow_nonneg (le_min hL.le (hr 0).le) _) hv'.le
    | succ k ih =>
      rw [sum_range_succ]
      by_cases h : r (k + 1) ≤ L
      · rw [ite_eq_left h, min_eq_right h]
        rw [min_eq_right ((hm (Nat.le_succ k)).trans h)] at ih
        refine (add_le_add_left ih _).trans ?_
        apply (le_div_iff₀ hv').2
        rw [add_mul, div_mul_cancel₀ _ hv'.ne', mul_sub, mul_one]
        have hh := hf k
        change r k ^ b ≤ v * r (k + 1) ^ b at hh
        rw [mul_comm v] at hh
        linarith only [hh]
      · rw [ite_eq_right h, add_zero]
        refine ih.trans (div_le_div_of_nonneg_right ?_ hv'.le)
        exact Real.rpow_le_rpow (le_min hL.le (hr k).le)
          (min_le_min_left L (hm (Nat.le_succ k))) hb.le
  cases n with
  | zero => exact div_nonneg (Real.rpow_nonneg hL.le _) hv'.le
  | succ k =>
    exact (hind k).trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (le_min hL.le (hr k).le) (min_le_left _ _) hb.le) hv'.le)

private theorem large_radius_sum {r : ℕ → ℝ} {L ν : ℝ}
    (hr : ∀ k, 0 < r k) (hg : ∀ k, 3 * r k ≤ r (k + 1))
    (hL : 0 < L) (hν : 0 < ν) (n : ℕ) :
    (∑ k ∈ range n, if L < r k then r k ^ (-ν) else 0) ≤
      L ^ (-ν) / (1 - (3 : ℝ) ^ (-ν)) := by
  let v := (3 : ℝ) ^ (-ν)
  have hv : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hν)
  have hv₀ : 0 ≤ v := Real.rpow_nonneg (by norm_num) _
  have hv' : 0 < 1 - v := sub_pos.mpr hv
  have hstep (k : ℕ) : r (k + 1) ^ (-ν) ≤ v * r k ^ (-ν) := by
    have h := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num : (0 : ℝ) < 3) (hr k)) (hg k) (neg_nonpos.mpr hν.le)
    rwa [Real.mul_rpow (by norm_num) (hr k).le] at h
  have hgeom (j k : ℕ) : r (j + k) ^ (-ν) ≤ r j ^ (-ν) * v ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, pow_succ]
      exact (hstep (j + k)).trans ((mul_le_mul_of_nonneg_left ih hv₀).trans_eq (by ring))
  by_cases hex : ∃ j, L < r j
  · let j := Nat.find hex
    have hj : L < r j := Nat.find_spec hex
    by_cases hjn : j ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjn
      rw [sum_range_add]
      have hzero : (∑ k ∈ range j, if L < r k then r k ^ (-ν) else 0) = 0 := by
        apply sum_eq_zero
        intro k hk
        rw [ite_eq_right]
        exact Nat.find_min hex (mem_range.1 hk)
      rw [hzero, zero_add]
      calc
        _ ≤ ∑ k ∈ range m, L ^ (-ν) * v ^ k := by
          apply sum_le_sum
          intro k _
          split
          · exact (hgeom j k).trans (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hL hj.le (neg_nonpos.mpr hν.le)) (pow_nonneg hv₀ _))
          · exact mul_nonneg (Real.rpow_nonneg hL.le _) (pow_nonneg hv₀ _)
        _ ≤ _ := by
          have hsum := (hasSum_geometric_of_lt_one hv₀ hv).mul_left (L ^ (-ν))
          rw [div_eq_mul_inv, ← hsum.tsum_eq]
          exact hsum.summable.sum_le_tsum _ (fun k _ =>
            mul_nonneg (Real.rpow_nonneg hL.le _) (pow_nonneg hv₀ k))
    · have hzero : (∑ k ∈ range n, if L < r k then r k ^ (-ν) else 0) = 0 := by
        apply sum_eq_zero
        intro k hk
        rw [ite_eq_right]
        exact Nat.find_min hex ((mem_range.1 hk).trans_le (le_of_not_ge hjn))
      rw [hzero]
      exact div_nonneg (Real.rpow_nonneg hL.le _) hv'.le
  · have hzero : (∑ k ∈ range n, if L < r k then r k ^ (-ν) else 0) = 0 := by
      apply sum_eq_zero
      intro k _
      rw [ite_eq_right]
      exact fun hk => hex ⟨k, hk⟩
    rw [hzero]
    exact div_nonneg (Real.rpow_nonneg hL.le _) hv'.le

/-- For any geometrically increasing radii, the sum of the factors in
Section 15 is at most a constant times L to the power -ν (Section 15). -/
theorem sum_block_factors {β ν : ℝ} (hν : 0 < ν) (hβ : ν < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ → ℝ) (L : ℝ), (∀ k, 0 < r k) →
      (∀ k, 3 * r k ≤ r (k + 1)) → 0 < L → ∀ n : ℕ,
      (∑ k ∈ range n, r k ^ (-ν) * min 1 ((r k / L) ^ β)) ≤ C * L ^ (-ν) := by
  let a := (1 - (3 : ℝ) ^ (-(β - ν)))⁻¹
  let b := (1 - (3 : ℝ) ^ (-ν))⁻¹
  have hb' : 0 < β - ν := sub_pos.mpr hβ
  have ha : 0 < a := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hb')))
  have hb : 0 < b := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hν)))
  refine ⟨a + b, add_pos ha hb, ?_⟩
  intro r L hr hg hL n
  have heq k :
      r k ^ (-ν) * min 1 ((r k / L) ^ β) ≤
        L ^ (-β) * (if r k ≤ L then r k ^ (β - ν) else 0) +
          (if L < r k then r k ^ (-ν) else 0) := by
    by_cases h : r k ≤ L
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h), add_zero]
      calc
        _ ≤ r k ^ (-ν) * (r k / L) ^ β :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg (hr k).le _)
        _ = _ := by
          rw [Real.div_rpow (hr k).le hL.le, Real.rpow_neg hL.le, div_eq_mul_inv,
            ← mul_assoc, ← Real.rpow_add (hr k),
            show -ν + β = β - ν by ring, mul_comm]
    · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), mul_zero, zero_add]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (hr k).le _) (min_le_left _ _)
  calc
    _ ≤ ∑ k ∈ range n, _ := sum_le_sum fun k _ => heq k
    _ ≤ L ^ (-β) * (L ^ (β - ν) / (1 - (3 : ℝ) ^ (-(β - ν)))) +
        L ^ (-ν) / (1 - (3 : ℝ) ^ (-ν)) := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (small_radius_sum hr hg hL hb' n)
        (Real.rpow_nonneg hL.le _)) (large_radius_sum hr hg hL hν n)
    _ = _ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hL]
      rw [show -β + (β - ν) = -ν by ring]
      dsimp [a, b]
      ring

end IsotropicDrift.CoverProb
