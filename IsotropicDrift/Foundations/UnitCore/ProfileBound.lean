/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The final bound on the repair profile

The two sums of Section 13, are bounded using the
radius separation and the count and amplification caps of e.rep.caps.
-/

public section

open PDE Filter
open scoped BigOperators Topology

namespace IsotropicDrift.Foundations.UnitCore

private theorem core_power_le {b t : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t) (ht : t ≤ 1)
    {d : ℕ} (hd : 3 ≤ d) : b ^ (d - 2) ≤ t := by
  calc
    b ^ (d - 2) ≤ b ^ (1 : ℕ) := pow_le_pow_of_le_one hb (hbt.trans ht) (by omega)
    _ ≤ t := by rwa [pow_one]

/-- The profile in Section 13, is at most (C r^{-.19\tau})
under the radius separation in the paper and the caps in the paper.
The count constant is dimensional and the eventual lower threshold on
the stage scale may depend on τ. -/
theorem eventually_repair_profile_le (d : ℕ) (hd : 3 ≤ d) (C_count : ℝ) (hC : 0 ≤ C_count) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ →
      ∀ᶠ r : ℝ in atTop,
      ∀ (N J W₀ : ℕ) (H₀ : ℝ), 1 ≤ H₀ → N ≤ W₀ → J ≤ W₀ →
        (W₀ : ℝ) ≤ C_count * Real.log r → H₀ ^ W₀ ≤ r ^ (0.0005 * τ) →
      ∀ (x : Vec d) (y : Fin N → Vec d) (z : Fin J → Vec d)
        (r_core : Fin N → ℝ) (r_hat : Fin J → ℝ),
        (∀ i, 0 ≤ r_core i ∧ r ^ (0.20 * τ) * r_core i ≤ vecEuclideanNorm (x - y i)) →
        (∀ j, 0 ≤ r_hat j) →
        H₀ ^ N * (∑ i, (r_core i / vecEuclideanNorm (x - y i)) ^ (d - 2)) +
          r ^ (-(2.05 * τ)) * (∑ j, (min 1 (4 * r_hat j / vecEuclideanNorm (x - z j))) ^ (d - 2))
          ≤ C * r ^ (-(0.19 * τ)) := by
  refine ⟨2 * C_count, mul_nonneg zero_le_two hC, fun τ hτ => ?_⟩
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < 0.009 * τ by positivity)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall] with r hr hlog
  intro N J W₀ H₀ hH₀ hNW hJW hcount hcap x y z r_core r_hat hcore hhat
  have hr₀ := zero_lt_one.trans_le hr
  have hlog' : Real.log r ≤ r ^ (0.009 * τ) := by
    have hpos := Real.rpow_pos_of_pos hr₀ (0.009 * τ)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hr), abs_of_pos hpos, one_mul]
      using hlog
  have hW : (W₀ : ℝ) ≤ C_count * r ^ (0.009 * τ) :=
    hcount.trans (mul_le_mul_of_nonneg_left hlog' hC)
  have hN : (N : ℝ) ≤ C_count * r ^ (0.009 * τ) := (by exact_mod_cast hNW : (N : ℝ) ≤ W₀).trans hW
  have hJ : (J : ℝ) ≤ C_count * r ^ (0.009 * τ) := (by exact_mod_cast hJW : (J : ℝ) ≤ W₀).trans hW
  have hH : H₀ ^ N ≤ r ^ (0.0005 * τ) := (pow_le_pow_right₀ hH₀ hNW).trans hcap
  have hc (i : Fin N) : (r_core i / vecEuclideanNorm (x - y i)) ^ (d - 2) ≤ r ^ (-(0.20 * τ)) := by
    obtain ⟨hri, hi⟩ := hcore i
    let D := vecEuclideanNorm (x - y i)
    have hDb : 0 ≤ D := vecEuclideanNorm_nonneg _
    have hR : 0 < r ^ (0.20 * τ) := Real.rpow_pos_of_pos hr₀ _
    have hdiv : r_core i / D ≤ r ^ (-(0.20 * τ)) := by
      rcases hDb.eq_or_lt with he | hp
      · rw [← he, div_zero]
        exact Real.rpow_nonneg hr₀.le _
      · rw [Real.rpow_neg hr₀.le]
        apply (div_le_iff₀ hp).2
        exact (le_inv_mul_iff₀ hR).2 (by simpa only [mul_comm] using hi)
    exact core_power_le (div_nonneg hri hDb) hdiv
      (Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith only [hτ])) hd
  have hcan (j : Fin J) :
      (min 1 (4 * r_hat j / vecEuclideanNorm (x - z j))) ^ (d - 2) ≤ 1 := by
    apply pow_le_one₀ _ (min_le_left _ _)
    exact le_min zero_le_one (div_nonneg (mul_nonneg (by norm_num) (hhat j))
      (vecEuclideanNorm_nonneg _))
  have hs_core : (∑ i, (r_core i / vecEuclideanNorm (x - y i)) ^ (d - 2)) ≤
      (N : ℝ) * r ^ (-(0.20 * τ)) := by
    calc
      _ ≤ ∑ _i : Fin N, r ^ (-(0.20 * τ)) := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs_can : (∑ j, (min 1 (4 * r_hat j / vecEuclideanNorm (x - z j))) ^ (d - 2)) ≤ J := by
    calc
      _ ≤ ∑ _j : Fin J, (1 : ℝ) := Finset.sum_le_sum fun j _ => hcan j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hp1 : H₀ ^ N * (∑ i, (r_core i / vecEuclideanNorm (x - y i)) ^ (d - 2)) ≤
      C_count * r ^ (-(0.19 * τ)) := by
    calc
      _ ≤ r ^ (0.0005 * τ) * ((N : ℝ) * r ^ (-(0.20 * τ))) :=
        mul_le_mul hH hs_core (Finset.sum_nonneg fun _ _ => pow_nonneg
          (div_nonneg (hcore _).1 (vecEuclideanNorm_nonneg _)) _) (Real.rpow_nonneg hr₀.le _)
      _ ≤ r ^ (0.0005 * τ) * ((C_count * r ^ (0.009 * τ)) * r ^ (-(0.20 * τ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hr₀.le _))
          (Real.rpow_nonneg hr₀.le _)
      _ = C_count * r ^ (0.0005 * τ + 0.009 * τ + (-(0.20 * τ))) := by
        rw [Real.rpow_add hr₀, Real.rpow_add hr₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr
        (by linarith only [hτ])) hC
  have hp2 : r ^ (-(2.05 * τ)) *
        (∑ j, (min 1 (4 * r_hat j / vecEuclideanNorm (x - z j))) ^ (d - 2)) ≤
      C_count * r ^ (-(0.19 * τ)) := by
    calc
      _ ≤ r ^ (-(2.05 * τ)) * (C_count * r ^ (0.009 * τ)) :=
        mul_le_mul_of_nonneg_left (hs_can.trans hJ) (Real.rpow_nonneg hr₀.le _)
      _ = C_count * r ^ (-(2.05 * τ) + 0.009 * τ) := by rw [Real.rpow_add hr₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr
        (by linarith only [hτ])) hC
  linarith only [hp1, hp2]

end IsotropicDrift.Foundations.UnitCore
