/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Range

/-!
# Iterating the local comparison over geometric scales

On unobstructed scales the growth per step is small. At a bounded number of
obstructed scales and at the last partial scale, the proof uses only the
volume ratio between the balls.
-/

public section

namespace IsotropicDrift.Foundations.GradientCore

private theorem two_factor_iteration {e : ℕ → ℝ} {P Q : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (he : 0 ≤ e 0) (bad : ℕ → Prop) [DecidablePred bad] :
    ∀ (m : ℕ),
      (∀ j < m, e (j + 1) ≤ (if bad j then Q else P) * e j) →
      e m ≤ P ^ m * Q ^ ((Finset.range m).filter bad).card * e 0 := by
  intro m
  induction m with
  | zero => intro _; simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, pow_zero,
      one_mul, le_refl]
  | succ m ih =>
    intro hstep
    have hprev := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    let b := ((Finset.range m).filter bad).card
    have hcount : ((Finset.range (m + 1)).filter bad).card = b + (if bad m then 1 else 0) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      have hnot : m ∉ (Finset.range m).filter bad :=
        fun hm => Nat.lt_irrefl m (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      split
      · rw [Finset.card_insert_of_notMem hnot]
      · simp only [add_zero, b]
    rw [hcount, pow_succ]
    have hP₀ := zero_le_one.trans hP
    have hQ₀ := zero_le_one.trans hQ
    by_cases hm : bad m
    · simp only [ite_eq_left hm]
      calc
        e (m + 1) ≤ Q * e m := by simpa only [ite_eq_left hm] using hstep m (Nat.lt_succ_self m)
        _ ≤ Q * (P ^ m * Q ^ b * e 0) := mul_le_mul_of_nonneg_left hprev hQ₀
        _ ≤ (P ^ m * P) * Q ^ (b + 1) * e 0 := by
          rw [pow_succ]
          calc
            _ = (P ^ m * 1) * (Q ^ b * Q) * e 0 := by ring
            _ ≤ _ := by
              gcongr
    · simp only [ite_eq_right hm, add_zero]
      calc
        e (m + 1) ≤ P * e m := by simpa only [ite_eq_right hm] using hstep m (Nat.lt_succ_self m)
        _ ≤ P * (P ^ m * Q ^ b * e 0) := mul_le_mul_of_nonneg_left hprev hP₀
        _ = (P ^ m * P) * Q ^ b * e 0 := by ring

/-- The first inequality of `e.grad.iter` (Section 8).
Here `m` is the number of full geometric steps and `J` bounds the number
of obstructed steps. The factor for the last partial step is
`ψ^(-d/2)`. -/
theorem scale_error_le (d : ℕ) {ψ ν r u₀ J : ℝ}
    (hψ : 0 < ψ) (hψ₁ : ψ ≤ 1) (hν : 0 ≤ ν) (hu₀ : 0 < u₀)
    (m : ℕ) (hscale : u₀ ≤ ψ ^ m * r)
    (bad : ℕ → Prop) [DecidablePred bad]
    (hcount : (((Finset.range m).filter bad).card : ℝ) ≤ J)
    (e : ℕ → ℝ) (ePartial : ℝ) (he : 0 ≤ e 0)
    (hstep : ∀ j < m, e (j + 1) ≤ (if bad j then ψ ^ (-(d : ℝ) / 2) else ψ ^ (-ν)) * e j)
    (hpartial : ePartial ≤ ψ ^ (-(d : ℝ) / 2) * e m) :
    ePartial ≤ ψ ^ (-(J + 1) * d / 2) * (r / u₀) ^ ν * e 0 := by
  have hP : 1 ≤ ψ ^ (-ν) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hψ hψ₁ (neg_nonpos.mpr hν)
  have hneg : -(d : ℝ) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num)
  have hQ : 1 ≤ ψ ^ (-(d : ℝ) / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hψ hψ₁ hneg
  have hpre := two_factor_iteration hP hQ he bad m hstep
  let b := ((Finset.range m).filter bad).card
  have hgeom : (ψ ^ (-ν)) ^ m ≤ (r / u₀) ^ ν := by
    have hdiv : (ψ ^ m)⁻¹ ≤ r / u₀ := by
      have hψm := pow_pos hψ m
      apply (le_div_iff₀ hu₀).2
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ hψm).2 (by simpa only [mul_comm r] using hscale)
    calc
      _ = ((ψ ^ m)⁻¹) ^ ν := by
        rw [Real.rpow_neg hψ.le, inv_pow, Real.inv_rpow (pow_nonneg hψ.le _),
          ← Real.rpow_natCast_mul hψ.le, ← Real.rpow_mul_natCast hψ.le, mul_comm ν]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hdiv hν
  have hbad : (ψ ^ (-(d : ℝ) / 2)) ^ b ≤ ψ ^ (-(d : ℝ) / 2 * J) := by
    rw [← Real.rpow_mul_natCast hψ.le]
    exact Real.rpow_le_rpow_of_exponent_ge hψ hψ₁
      (mul_le_mul_of_nonpos_left hcount hneg)
  have hgeom₀ : 0 ≤ (r / u₀) ^ ν := (pow_nonneg (by positivity) m).trans hgeom
  calc
    ePartial ≤ ψ ^ (-(d : ℝ) / 2) * e m := hpartial
    _ ≤ ψ ^ (-(d : ℝ) / 2) * ((ψ ^ (-ν)) ^ m * (ψ ^ (-(d : ℝ) / 2)) ^ b * e 0) :=
      mul_le_mul_of_nonneg_left hpre (by positivity)
    _ ≤ ψ ^ (-(d : ℝ) / 2) * ((r / u₀) ^ ν * ψ ^ (-(d : ℝ) / 2 * J) * e 0) := by
      gcongr
    _ = _ := by
      rw [show -(J + 1) * (d : ℝ) / 2 = -(d : ℝ) / 2 + -(d : ℝ) / 2 * J by ring,
        Real.rpow_add hψ]
      ring

end IsotropicDrift.Foundations.GradientCore

end
