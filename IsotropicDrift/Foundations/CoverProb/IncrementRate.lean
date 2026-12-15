/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import IsotropicDrift.Foundations.CoverProb.Increment
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Foundations.Params.Exponents

/-!
# Absorbing the two terms in the density increment bound

The scale arithmetic in Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

private theorem stage_exponent_eq {d : ℕ} {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]

/-- The Hölder expression in Section 15 is at most the right side of
Section 15. The bounds for a and b are the update and contact bounds in Section 15,
from Proposition p.update(a) (Section 4, proved in 11)
and Section 14. Before the first admission, b is zero.
The base-size condition is Appendix A and Section 15. -/
theorem density_increment_rate {d : ℕ} {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (hd : 3 ≤ d) (hm : 40 ≤ S.mBase)
    (k : ℕ) (hr₀ : 60 ≤ S.r k ^ (K.tau α / 2))
    (q : ℝ) (hq : 1 ≤ q) (hord : 40 * q * K.tau α ≤ (K.upsilon α : ℝ) * K.delta1 α)
    (a b : ℝ) (hb : 0 ≤ b)
    (ha : a ≤ (10 : ℝ)^(-4 : ℤ) * S.r k ^ (11 * K.delta1 α / 10 - 3 * K.tau α / 2))
    (hprob : b ≤ if 8 ≤ k then 2 * S.r (k - 8) ^ (-(K.upsilon α : ℝ) * K.delta1 α / 2) else 0) :
    15 * a + 10 * b ^ (1 / (2 * q)) ≤ S.r k ^ (K.delta1 α - K.tau α) := by
  let τ := K.tau α
  let δ := K.delta1 α
  let r := S.r k
  have ht : 0 < τ := K.tau_pos S.one_lt_alpha
  have htmax : τ ≤ 1 / 128 := K.tau_bounds.1
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hp : 0 < 1 / (2 * q) := by positivity
  have hp' : 1 / (2 * q) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith only [hq])
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ : 0 < δ := by dsimp [δ]; rw [K.delta1_eq]; exact div_pos ht (by positivity)
  have hδ' : δ ≤ τ := by
    dsimp only [δ, τ]
    rw [K.delta1_eq, div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right ht.le (by linarith only [hd'])
  have hstage (j : ℕ) : 1 ≤ S.r j := one_le_pow₀ (by norm_num)
  have hr : 1 ≤ r := hstage k
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hA : 15 * a ≤ (1 / 2 : ℝ) * r ^ (δ - τ) := calc
    _ ≤ (15 * (10 : ℝ)^(-4 : ℤ)) * r ^ (11 * δ / 10 - 3 * τ / 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ha (by norm_num)
    _ ≤ (1 / 2 : ℝ) * r ^ (δ - τ) :=
      mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hδ', ht]))
        (Real.rpow_nonneg hrp.le _) (by norm_num)
  have hB : 10 * b ^ (1 / (2 * q)) ≤ (1 / 2 : ℝ) * r ^ (δ - τ) := by
    by_cases hk : 8 ≤ k
    · let R := S.r (k - 8)
      let U : ℝ := K.upsilon α
      have hR : 1 ≤ R := hstage _
      have hRp : 0 < R := zero_lt_one.trans_le hR
      have hRr : (3 : ℝ) ^ (-10 : ℝ) * r ^ (1 - 4 * τ) ≤ R := by
        have h := ((Scales.entrance_a ht htmax hm).2.1 (k + 2) (by omega)).1
        have heq : k + 2 - 8 = k - 8 + 2 := by omega
        rw [heq] at h
        simpa only [r, R, ScaleParameters.r, ScaleParameters.m, stage_exponent_eq, Scales.radius] using h
      rw [ite_eq_left hk] at hprob
      have hexp : (-U * δ / 2) * (1 / (2 * q)) ≤ -(10 * τ) := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        change 40 * q * τ ≤ U * δ at hord
        linarith only [hord]
      have hpow : R ^ (-(10 * τ)) ≤ 3 * r ^ (-(9 * τ)) := by
        have h := Real.rpow_le_rpow_of_nonpos (by positivity) hRr (by linarith only [ht] : -(10 * τ) ≤ 0)
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_mul hrp.le] at h
        exact h.trans (mul_le_mul (by
          apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) _).trans_eq (Real.rpow_one 3)
          linarith only [htmax]) (Real.rpow_le_rpow_of_exponent_le hr (by
            have hh := mul_le_mul_of_nonneg_left htmax ht.le
            nlinarith only [hh, ht]))
          (Real.rpow_nonneg hrp.le _) (by norm_num))
      have hsmall : 60 * r ^ (-(9 * τ)) ≤ (1 / 2 : ℝ) * r ^ (δ - τ) := by
        have hh : 120 ≤ r ^ (δ + 8 * τ) := calc
          _ ≤ 60 ^ (2 : ℕ) := by norm_num
          _ ≤ (r ^ (τ / 2)) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hr₀ _
          _ ≤ _ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hrp.le]
            apply Real.rpow_le_rpow_of_exponent_le hr
            norm_num
            linarith only [ht, hδ]
        suffices 120 * r ^ (-(9 * τ)) ≤ r ^ (δ - τ) by linarith only [this]
        calc
          _ ≤ r ^ (δ + 8 * τ) * r ^ (-(9 * τ)) :=
            mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hrp.le _)
          _ = _ := by rw [← Real.rpow_add hrp]; congr 1; ring
      calc
        _ ≤ 10 * (2 * R ^ (-U * δ / 2)) ^ (1 / (2 * q)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hprob hp.le) (by norm_num)
        _ = 10 * ((2 : ℝ) ^ (1 / (2 * q)) * R ^ ((-U * δ / 2) * (1 / (2 * q)))) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hRp.le _), ← Real.rpow_mul hRp.le]
        _ ≤ 10 * (2 * R ^ (-(10 * τ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp').trans_eq (Real.rpow_one 2))
            (Real.rpow_le_rpow_of_exponent_le hR hexp) (Real.rpow_nonneg hRp.le _) (by norm_num))
            (by norm_num)
        _ ≤ 60 * r ^ (-(9 * τ)) := by linarith only [hpow]
        _ ≤ _ := hsmall
    · simp only [ite_eq_right hk] at hprob
      rw [le_antisymm hprob hb, Real.zero_rpow hp.ne', mul_zero]
      positivity
  exact (add_le_add hA hB).trans_eq (by ring)

open MeasureTheory Set
open scoped ENNReal

/-- The abstract unit-volume version of e.end.increment (Section 15).
The deterministic off-event bound uses Section 11 and
Section 13. The rare event uses Section 14.
The two moment bounds are the H6 consequence at Section 15 (Section 3,
proved by Proposition p.moments in Section 14). -/
theorem density_increment {d : ℕ} {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (hd : 3 ≤ d) (hm : 40 ≤ S.mBase)
    (k : ℕ) (hr₀ : 60 ≤ S.r k ^ (K.tau α / 2))
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] {P : Measure Ω} {ν : Measure V}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {q : ℝ≥0∞} (hq : 1 ≤ q) (hqtop : q ≠ ∞)
    (hord : 40 * q.toReal * K.tau α ≤ (K.upsilon α : ℝ) * K.delta1 α)
    (W : Set Ω) (hW : MeasurableSet W) (u v : Ω → V → ℝ) (p : ℕ)
    (A B : Ω → ℝ) (hA : MemLp A (2 * q) P) (hB : MemLp B (2 * q) P)
    (hAmom : lpNorm A (2 * q) P ≤ 5) (hBmom : lpNorm B (2 * q) P ≤ 5)
    (hu : ∀ ω x, 0 ≤ u ω x ∧ u ω x ^ p ≤ A ω)
    (hv : ∀ ω x, 0 ≤ v ω x ∧ v ω x ^ p ≤ B ω)
    (hF : AEStronglyMeasurable (fun ω => ∫ x, |v ω x ^ p - u ω x ^ p| ∂ν) P)
    {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ (10 : ℝ)^(-4 : ℤ) * S.r k ^ (11 * K.delta1 α / 10 - 3 * K.tau α / 2))
    (hprob : P.real W ≤ if 8 ≤ k then
      2 * S.r (k - 8) ^ (-(K.upsilon α : ℝ) * K.delta1 α / 2) else 0)
    (hoff : ∀ ω ∉ W, ∀ x, |v ω x ^ p - u ω x ^ p| ≤ 3 * a * u ω x ^ p) :
    MemLp (fun ω => ∫ x, |v ω x ^ p - u ω x ^ p| ∂ν) q P ∧
    lpNorm (fun ω => ∫ x, |v ω x ^ p - u ω x ^ p| ∂ν) q P ≤ S.r k ^ (K.delta1 α - K.tau α) := by
  have h := density_increment_lp hq hqtop W hW u v p A B hA hB hAmom hBmom hu hv hF ha le_rfl hoff
  have hq' : 1 ≤ q.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hqtop hq
  exact ⟨h.1, h.2.trans (density_increment_rate S hd hm k hr₀ q.toReal hq' hord a _ (by positivity)
    ha' hprob)⟩

end IsotropicDrift.CoverProb
