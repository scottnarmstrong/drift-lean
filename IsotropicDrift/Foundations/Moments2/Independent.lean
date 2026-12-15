/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
import Homogenization.Probability.IndependentSums.Rosenthal.Corollaries

/-!
# Moments of independent centred sums

The uniform moment bound follows from the polynomial Rosenthal inequality.
-/

public section

namespace IsotropicDrift.Moments2

open MeasureTheory ProbabilityTheory
open Homogenization.IndependentSums

private theorem pow_root {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : q ≠ 0) :
    (x ^ (1 / (q : ℝ))) ^ q = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq),
    Real.rpow_one]

/-- The moment constant is uniform in the law, the index set, and the individual bound. -/
theorem exists_even_moment_bound (q : ℕ) (hq : Even q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (s : Finset ι) (Y : ι → Ω → ℝ) (a : ℝ),
        0 ≤ a → iIndepFun Y μ → (∀ i, Measurable (Y i)) →
        (∀ i ∈ s, Integrable (fun ω => |Y i ω| ^ q) μ) →
        (∀ i ∈ s, (∫ ω, Y i ω ∂μ) = 0) →
        (∀ i ∈ s, (∫ ω, |Y i ω| ^ q ∂μ) ≤ a ^ q) →
        (∫ ω, |∑ i ∈ s, Y i ω| ^ q ∂μ) ≤ (C * Real.sqrt s.card * a) ^ q := by
  obtain rfl | hq0 := eq_or_ne q 0
  · refine ⟨1, zero_lt_one, ?_⟩
    intros
    simp
  have hq2 : 2 ≤ q := by
    obtain ⟨k, hk⟩ := hq
    omega
  let B := max 0 rosenthalBennettIntegralConst
  let C := 2 * (q : ℝ) + 4 * B * Real.sqrt q
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast (show 0 < 2 * q by omega))
      (mul_nonneg (mul_nonneg (by norm_num) hB) (Real.sqrt_nonneg _))
  intro Ω ι _ μ _ s Y a ha hind hmeas hint hmean hmom
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [hq0]
  have haRoot : (a ^ q) ^ (1 / (q : ℝ)) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq0),
      Real.rpow_one]
  have hp : 0 ≤ 1 / (q : ℝ) := by positivity
  have hroot i (hi : i ∈ s) : (∫ ω, |Y i ω| ^ q ∂μ) ^ (1 / (q : ℝ)) ≤ a := by
    rw [← haRoot]
    exact Real.rpow_le_rpow (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _) (hmom i hi) hp
  have h := integral_abs_finsetSum_pow_rpow_inv_le_rosenthal_uniform_polynomial_of_iIndepFun_of_integral_eq_zero
    hs hq2 ha hind hmeas hint hmean hroot
  have hcard : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have hcardRoot : (s.card : ℝ) ^ (1 / (q : ℝ)) ≤ Real.sqrt s.card := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hcard
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq2))
  have hfactor : 0 ≤ Real.sqrt s.card * a := mul_nonneg (Real.sqrt_nonneg _) ha
  have hbound :
      2 * (q : ℝ) * ((s.card : ℝ) ^ (1 / (q : ℝ)) * a) +
        4 * rosenthalBennettIntegralConst * (Real.sqrt q * (Real.sqrt s.card * a)) ≤
        C * Real.sqrt s.card * a := calc
    _ ≤ 2 * (q : ℝ) * (Real.sqrt s.card * a) +
        4 * B * (Real.sqrt q * (Real.sqrt s.card * a)) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardRoot ha)
        (by positivity)) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
          (mul_nonneg (Real.sqrt_nonneg _) hfactor))
    _ = _ := by dsimp [C]; ring
  rw [← pow_root (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _) hq0]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ =>
    pow_nonneg (abs_nonneg _) _) _) (h.trans hbound) _
