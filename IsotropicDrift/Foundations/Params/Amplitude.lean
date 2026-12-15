/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Mark weights and amplitude

The mark weights are fixed by the scales. The amplitude can then be chosen
after the base exponent, as in Appendix A.
-/

public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

private theorem shifted_eq (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [mShifted, Scales.exponent, ih]

/-- Geometric growth of log radii, Appendix A and Section 14. -/
theorem log_r_growth (h : ℕ) :
    (1 + K.tau α / 2) ^ h * Real.log (S.r 0) ≤ Real.log (S.r h) := by
  cases h with
  | zero => rw [pow_zero, one_mul]
  | succ h =>
    simp only [r, Real.log_pow, m, S.shifted_eq]
    rw [← mul_assoc]
    have hi := (Scales.exponent_iterate (m₀ := S.mBase)
      (K.tau_pos S.one_lt_alpha).le 2 (h + 1) (by omega)).1
    rw [Nat.add_comm 2 (h + 1)] at hi
    exact mul_le_mul_of_nonneg_right hi (Real.log_nonneg (by norm_num))

private theorem log_radius_pos (h : ℕ) : 0 < Real.log (S.r h) := by
  have ht := K.tau_pos S.one_lt_alpha
  have hm : 0 < S.m h := by
    unfold m
    rw [S.shifted_eq]
    exact S.one_le_mBase.trans ((Nat.le_add_right _ _).trans
      (Scales.base_add_le_exponent ht S.one_le_mBase (h + 2)))
  rw [r, Real.log_pow]
  exact mul_pos (Nat.cast_pos.mpr hm) (Real.log_pos (by norm_num))

/-- The mark weights in Appendix A and Section 14. -/
theorem tsum_mark_weights_le (hd : 3 ≤ d) {A' : ℝ} (hA : 0 ≤ A')
    (hlog : 64 * (67 : ℝ) ^ d * A' * (1 + 2 / K.tau α) /
      ((K.upsilon α : ℝ) * K.delta1 α) ≤ Real.log (S.r 0)) :
    (∑' h : ℕ, 16 * (67 : ℝ) ^ d * A' /
      ((K.upsilon α : ℝ) * K.delta1 α * Real.log (S.r h))) ≤ 1 / 4 := by
  have ht := K.tau_pos S.one_lt_alpha
  have hm := (K.upsilon_bounds hd S.one_lt_alpha).2.2.1
  have hdelta : 0 < K.delta α := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [K.delta_eq]
    positivity
  have hU : (0 : ℝ) < K.upsilon α := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    by_contra! hc
    have hnp := mul_nonpos_of_nonpos_of_nonneg hc hdelta.le
    linarith only [hm, hnp, hd']
  have hδ₁ : 0 < K.delta1 α := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [K.delta1_eq]
    positivity
  let B := (K.upsilon α : ℝ) * K.delta1 α
  let a := 1 + K.tau α / 2
  let c := 16 * (67 : ℝ) ^ d * A' / (B * Real.log (S.r 0))
  have ha : 1 < a := by dsimp [a]; linarith only [ht]
  have ha0 := zero_lt_one.trans ha
  have hB : 0 < B := mul_pos hU hδ₁
  have hlog0 := S.log_radius_pos 0
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hdom (h : ℕ) : 16 * (67 : ℝ) ^ d * A' /
        (B * Real.log (S.r h)) ≤ c * (a⁻¹) ^ h := by
    have hs := S.log_r_growth h
    calc
      _ ≤ 16 * (67 : ℝ) ^ d * A' / (B * (a ^ h * Real.log (S.r 0))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hs hB.le)
      _ = _ := by
        dsimp only [c]
        rw [inv_pow, ← div_eq_mul_inv, div_div]
        congr 1
        ring
  have hsum := (hasSum_geometric_of_lt_one (inv_nonneg.mpr ha0.le)
    (inv_lt_one_of_one_lt₀ ha)).mul_left c
  have hs := Summable.of_nonneg_of_le (fun h => show 0 ≤
    16 * (67 : ℝ) ^ d * A' / (B * Real.log (S.r h)) from
      div_nonneg (by positivity) (mul_pos hB (S.log_radius_pos h)).le) hdom hsum.summable
  refine (hs.tsum_le_tsum hdom hsum.summable).trans ?_
  rw [hsum.tsum_eq, ← div_eq_mul_inv]
  have he : (1 - a⁻¹)⁻¹ = 1 + 2 / K.tau α := by
    dsimp [a]
    field_simp [ht.ne']
    ring
  rw [div_eq_mul_inv, he]
  have hh := (div_le_iff₀ hB).mp hlog
  have hh' : 16 * (67 : ℝ) ^ d * A' / (B * Real.log (S.r 0)) *
      (1 + 2 / K.tau α) ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos hB hlog0)).mpr
    linarith only [hh]
  exact hh'

/-- The last choice in Appendix A, using the bound on total drift
weight in Section 14 and the stage-zero bound in Section 10. -/
theorem exists_amplitude_threshold (Cb C : ℝ) (hCb : 0 < Cb) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ K.c0 ∧
      η₀ ≤ (10 : ℝ)⁻¹ ^ 4 * S.eps 0 * S.bigL 0 ^ (-5 / 4 : ℝ) /
        (3 * Cb * S.r 0 * ((S.m 0 : ℝ) ^ 2 + 1)) ∧
      ∀ η : ℝ, η ≤ η₀ → ∀ (N : ℕ) (σ : Fin N → ℝ),
        (∀ i, 0 ≤ σ i) →
        (∑ i, 4 * (K.upsilon α : ℝ) * σ i) ≤
          C * η * (S.r 0 + ∑' n : ℕ, S.r n ^ (-15 * K.tau α)) →
        0 ≤ η →
        (∑ i, 4 * (K.upsilon α : ℝ) * σ i) ≤ 1 / 4 ∧
          ∀ i, 6 * (K.upsilon α : ℝ) * σ i ≤ 1 / 10 ^ 3 := by
  let D := (10 : ℝ)⁻¹ ^ 4 * S.eps 0 * S.bigL 0 ^ (-5 / 4 : ℝ) /
    (3 * Cb * S.r 0 * ((S.m 0 : ℝ) ^ 2 + 1))
  let R := S.r 0 + ∑' n : ℕ, S.r n ^ (-15 * K.tau α)
  have hr (n : ℕ) : 0 < S.r n := by unfold r; positivity
  have hR : 0 < R := add_pos_of_pos_of_nonneg (hr 0)
    (tsum_nonneg (fun n => Real.rpow_nonneg (hr n).le _))
  have hL : 0 < S.bigL 0 := div_pos (hr _) (hr _)
  have heps : 0 < S.eps 0 := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
  have hD : 0 < D := by
    dsimp only [D]
    exact div_pos (mul_pos (mul_pos (by norm_num) heps) (Real.rpow_pos_of_pos hL _))
      (mul_pos (mul_pos (mul_pos (by norm_num) hCb) (hr 0)) (by positivity))
  have hcap : 0 < max 1 C * R := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hR
  let T := (1 / 1500 : ℝ) / (max 1 C * R)
  refine ⟨min K.c0 (min D T), lt_min K.c0_pos (lt_min hD (div_pos (by norm_num) hcap)),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro η hη N σ hσ hsum hη0
  have hηT := hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT := (le_div_iff₀ hcap).mp hηT
  have hsum' : (∑ i, 4 * (K.upsilon α : ℝ) * σ i) ≤ (1 / 1500 : ℝ) := by
    calc
      _ ≤ C * η * R := hsum
      _ ≤ (max 1 C * η) * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 C) hη0) hR.le
      _ ≤ _ := by linarith only [hT]
  refine ⟨hsum'.trans (by norm_num), fun i => ?_⟩
  have hi := Finset.single_le_sum (f := fun i => 4 * (K.upsilon α : ℝ) * σ i)
    (fun j _ => mul_nonneg (by positivity) (hσ j)) (Finset.mem_univ i)
  linarith only [hi, hsum']

end IsotropicDrift.ScaleParameters

end
