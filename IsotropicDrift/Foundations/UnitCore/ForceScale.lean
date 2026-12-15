/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The stage-scale power in the forced estimate

The last inequality of Section 13, follows from (T2),
e.rep.caps, e.rep.sizes, and the definitions of the stage tolerance and
scale ratio. The entrance threshold can depend on τ and the dimensional
constants.
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Foundations.UnitCore

private theorem power_half_ratio_le {r T a τ : ℝ} (hr : 0 < r) (hT : 0 < T)
    (ha : 0 ≤ a) (hsize : 4 * a ≤ 0.01 * r ^ (-(2.25 * τ)) * T) :
    (a / T) ^ (1 / 2 : ℝ) ≤ r ^ (-(1.125 * τ)) := by
  let z := r ^ (-(2.25 * τ))
  have hz : 0 ≤ z := Real.rpow_nonneg hr.le _
  have hdiv : a / T ≤ z := by
    apply (div_le_iff₀ hT).2
    calc
      a ≤ 4 * a := by linarith only [ha]
      _ ≤ (0.01 : ℝ) * z * T := hsize
      _ ≤ z * T := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hz (by norm_num)) hT.le
  calc
    _ ≤ z ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (div_nonneg ha hT.le) hdiv (by norm_num)
    _ = _ := by dsimp [z]; rw [← Real.rpow_mul hr.le]; congr 1; ring

private theorem tolerance_mul_ratio_le {r T L ε τ : ℝ} (hr : 1 ≤ r) (hrT : r ≤ T)
    (hτ : 0 < τ) (hL : T ^ (τ / 2) ≤ L)
    (hεT : ε ≤ 0.0001 * T ^ (-τ)) :
    ε * L ^ (-(5 / 4 : ℝ)) ≤ r ^ (-(1.625 * τ)) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hT := hr₀.trans_le hrT
  have hLt : 0 < T ^ (τ / 2) := Real.rpow_pos_of_pos hT _
  have hL' : 0 < L := hLt.trans_le hL
  have hLpower : L ^ (-(5 / 4 : ℝ)) ≤ T ^ (-(0.625 * τ)) := by
    calc
      _ ≤ (T ^ (τ / 2)) ^ (-(5 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hLt hL (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hT.le]; congr 1; ring
  have hε' : ε ≤ T ^ (-τ) :=
    hεT.trans (mul_le_of_le_one_left (Real.rpow_nonneg hT.le _) (by norm_num))
  calc
    _ ≤ T ^ (-τ) * T ^ (-(0.625 * τ)) :=
      mul_le_mul hε' hLpower (Real.rpow_nonneg hL'.le _) (Real.rpow_nonneg hT.le _)
    _ = T ^ (-(1.625 * τ)) := by rw [← Real.rpow_add hT]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hr₀ hrT (by linarith only [hτ])

/-- The scaled bound for the forced correction in Section 13.
The two dimensional constants precede the scale threshold. -/
theorem eventually_forced_scale_le (d : ℕ) (hd : 3 ≤ d)
    (C C_count : ℝ) (hC : 0 ≤ C) (hCount : 0 ≤ C_count) (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ r : ℝ in atTop,
    ∀ (T L ε r_max W₀ A : ℝ), r ≤ T → T ^ (τ / 2) ≤ L →
      0 ≤ ε → ε ≤ 0.0001 * T ^ (-τ) →
      0 ≤ r_max → 4 * r_max ≤ 0.01 * r ^ (-(2.25 * τ)) * T →
      1 ≤ W₀ → W₀ ≤ C_count * Real.log r →
      0 ≤ A → A ≤ r ^ (0.0005 * τ) →
      C * W₀ ^ (1 / (2 * (d : ℝ))) * A * (r_max / T) ^ (1 / 2 : ℝ) *
        ε * L ^ (-(5 / 4 : ℝ)) ≤ r ^ (-(2.60 * τ)) := by
  have hsmall := ((isLittleO_log_rpow_atTop (show 0 < 0.1 * τ by positivity)).const_mul_left
    (C * C_count)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall] with r hr hlog
  intro T L ε r_max W₀ A hrT hL hε hε' hmax hmax' hW hW' hA hA'
  have hr₀ := zero_lt_one.trans_le hr
  have hT := hr₀.trans_le hrT
  have hLp := (Real.rpow_pos_of_pos hT (τ / 2)).trans_le hL
  have hlog' : (C * C_count) * Real.log r ≤ r ^ (0.1 * τ) := by
    have hp : 0 ≤ (C * C_count) * Real.log r :=
      mul_nonneg (mul_nonneg hC hCount) (Real.log_nonneg hr)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg (Real.rpow_nonneg hr₀.le _),
      one_mul] using hlog
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hde : 1 / (2 * (d : ℝ)) ≤ 1 :=
    (div_le_iff₀ (by linarith only [hd'])).2 (by linarith only [hd'])
  have hWpow : C * W₀ ^ (1 / (2 * (d : ℝ))) ≤ r ^ (0.1 * τ) := by
    calc
      _ ≤ C * W₀ :=
        mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hW hde).trans_eq
          (Real.rpow_one _)) hC
      _ ≤ C * (C_count * Real.log r) := mul_le_mul_of_nonneg_left hW' hC
      _ ≤ _ := by simpa only [mul_assoc] using hlog'
  have hn₁ : 0 ≤ C * W₀ ^ (1 / (2 * (d : ℝ))) :=
    mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans hW) _)
  have hn₂ : 0 ≤ (r_max / T) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (div_nonneg hmax hT.le) _
  have hn₃ : 0 ≤ ε * L ^ (-(5 / 4 : ℝ)) := mul_nonneg hε (Real.rpow_nonneg hLp.le _)
  have hn₄ (s : ℝ) : 0 ≤ r ^ s := Real.rpow_nonneg hr₀.le s
  calc
    _ = (C * W₀ ^ (1 / (2 * (d : ℝ)))) * A * (r_max / T) ^ (1 / 2 : ℝ) *
        (ε * L ^ (-(5 / 4 : ℝ))) := by ring
    _ ≤ r ^ (0.1 * τ) * r ^ (0.0005 * τ) * r ^ (-(1.125 * τ)) * r ^ (-(1.625 * τ)) :=
      mul_le_mul (mul_le_mul (mul_le_mul hWpow hA' hA (hn₄ _))
        (power_half_ratio_le hr₀ hT hmax hmax') hn₂ (mul_nonneg (hn₄ _) (hn₄ _)))
        (tolerance_mul_ratio_le hr hrT hτ hL hε') hn₃ (by positivity)
    _ = r ^ (0.1 * τ + 0.0005 * τ - 1.125 * τ - 1.625 * τ) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      simp only [Real.rpow_add hr₀]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hτ])

end IsotropicDrift.Foundations.UnitCore
