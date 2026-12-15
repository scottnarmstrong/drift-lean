/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Params.RemainingRows
import IsotropicDrift.Foundations.Scales.Entrance
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Interval.Finset.Nat

/-! # Scale arithmetic for separated subsets and coincidences -/

public section

namespace IsotropicDrift.SeparatedProb

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem shifted_eq (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]

private theorem base_le (S : ScaleParameters K α) (j : ℕ) : S.mBase ≤ S.m j := by
  rw [ScaleParameters.m, shifted_eq]
  exact (Nat.le_add_right _ _).trans
    (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (j + 2))

private theorem m_mono (S : ScaleParameters K α) : Monotone S.m := by
  intro i j hij
  simp only [ScaleParameters.m, shifted_eq]
  exact (Scales.exponent_strictMono (K.tau_pos S.one_lt_alpha) S.one_le_mBase).monotone
    (Nat.add_le_add_right hij 2)

private theorem compare (S : ScaleParameters K α) (hbase : 40 ≤ S.mBase) {u h : ℕ}
    (hu : h < u) (hh : u - 9 ≤ h) : (S.m u : ℝ) < 1.33 * S.m h := by
  simp only [ScaleParameters.m, shifted_eq]
  have hc := (Scales.entrance_a (K.tau_pos S.one_lt_alpha) K.tau_bounds.1 hbase).2.2
    (u + 1) (h + 2) (by omega) (by omega)
  simpa only [Nat.add_assoc] using hc

/-- Numeric step of Section 14, using the cardinality bound from that line.
The threshold can depend on the failure-bound constant and the paper parameters. -/
theorem separated_intensity_bound (C : ℝ) (hC : 0 ≤ C) (hd : 3 ≤ d) (hα : 1 < α)
    (hD : 1 + 2.33 * (d : ℝ) ≤ (K.upsilon α : ℝ) * K.delta1 α / 8) :
    ∃ M : ℕ, ∀ (S : ScaleParameters K α), M ≤ S.mBase → ∀ (u h n : ℕ),
      h < u → u - 9 ≤ h → (n : ℝ) ≤ (62 * S.r u) ^ d →
      (n : ℝ) * (Real.exp (-(S.m h : ℝ) ^ 2) +
        C * (2 : ℝ) ^ K.upsilon α * S.r h ^ ((d : ℝ) - K.upsilon α * K.delta1 α)) ≤
      S.r h ^ (-(7 * ((K.upsilon α : ℝ) * K.delta1 α)) / 8) := by
  let D := (K.upsilon α : ℝ) * K.delta1 α
  let B : ℝ := (62 : ℝ) ^ d
  let A : ℝ := C * (2 : ℝ) ^ K.upsilon α
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_const_le_r_rpow K hα (2 * B * A)
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N, hN⟩ := ScaleParameters.eventually_separation_gaussian K hd hα B
  refine ⟨max 40 (max M N), fun S hbase u h n hu hh hn => ?_⟩
  have h40 := (le_max_left 40 (max M N)).trans hbase
  have hM' := (le_max_left M N).trans ((le_max_right 40 (max M N)).trans hbase)
  have hN' := (le_max_right M N).trans ((le_max_right 40 (max M N)).trans hbase)
  let r := S.r h
  have hr : 0 < r := by dsimp [r, ScaleParameters.r]; positivity
  have hr1 : 1 ≤ r := by dsimp [r, ScaleParameters.r]; exact one_le_pow₀ (by norm_num)
  have hu' : S.r u ≤ r ^ (1.33 : ℝ) := by
    change (3 : ℝ) ^ S.m u ≤ ((3 : ℝ) ^ S.m h) ^ (1.33 : ℝ)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (3 : ℝ), ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by simpa only [mul_comm] using (compare S h40 hu hh).le)
  have hcard : (n : ℝ) ≤ B * r ^ (1.33 * (d : ℝ)) := by
    refine hn.trans ?_
    rw [mul_pow]
    calc
      _ ≤ B * (r ^ (1.33 : ℝ)) ^ d :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by unfold ScaleParameters.r; positivity) hu' _) (by positivity)
      _ = _ := by rw [← Real.rpow_natCast (r ^ (1.33 : ℝ)), ← Real.rpow_mul hr.le]
  let target := r ^ (-(7 * D) / 8)
  have hg : (n : ℝ) * Real.exp (-(S.m h : ℝ) ^ 2) ≤ (1 / 2) * target := by
    have he := hN S hN' h
    have h2 : 1 ≤ (2 : ℝ) ^ K.upsilon α := one_le_pow₀ (by norm_num)
    have he' : B * (2 : ℝ) ^ K.upsilon α * r ^ (1.33 * (d : ℝ)) *
          Real.exp (-(S.m h : ℝ) ^ 2) ≤ (1 / 2) * target := by
      dsimp [target, D, r]
      rw [show -(7 * ((K.upsilon α : ℝ) * K.delta1 α)) / 8 =
        -7 * (K.upsilon α : ℝ) * K.delta1 α / 8 by ring]
      exact he
    refine (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity : 0 ≤ B) h2) (Real.rpow_nonneg hr.le _))
      (Real.exp_nonneg _)).trans he'
  have hp : (n : ℝ) * (A * r ^ ((d : ℝ) - D)) ≤ (1 / 2) * target := by
    have hcoef : B * A ≤ (1 / 2 : ℝ) * r := by
      have he := hM S hM' h
      rw [Real.rpow_one] at he
      change 2 * B * A ≤ r at he
      linarith only [he]
    calc
      _ ≤ (B * r ^ (1.33 * (d : ℝ))) * (A * r ^ ((d : ℝ) - D)) :=
        mul_le_mul_of_nonneg_right hcard (by dsimp [A]; positivity)
      _ = (B * A) * r ^ (2.33 * (d : ℝ) - D) := by
        rw [← show (1.33 * (d : ℝ) : ℝ) + ((d : ℝ) - D) = 2.33 * (d : ℝ) - D by ring,
          Real.rpow_add hr]
        ring
      _ ≤ ((1 / 2 : ℝ) * r) * r ^ (2.33 * (d : ℝ) - D) :=
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr.le _)
      _ ≤ (1 / 2) * target := by
        have he : r * r ^ (2.33 * (d : ℝ) - D) = r ^ (1 + (2.33 * (d : ℝ) - D)) := by
          rw [Real.rpow_add hr, Real.rpow_one]
        rw [mul_assoc, he]
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        exact Real.rpow_le_rpow_of_exponent_le hr1 (by
          change 1 + 2.33 * (d : ℝ) ≤ D / 8 at hD
          linarith only [hD])
  change ((n : ℝ) * (Real.exp (-(S.m h : ℝ) ^ 2) + A * r ^ ((d : ℝ) - D)) ≤ target)
  rw [mul_add]
  linarith only [hg, hp]

/-- The chain of exponential inequalities in Section 14. -/
theorem coincidence_exponents (S : ScaleParameters K α) (hd : 3 ≤ d)
    (hbase : 40 ≤ S.mBase) (t j : ℕ) (hjt : j < t) (htj : t - 9 ≤ j) :
    let D := (K.upsilon α : ℝ) * K.delta1 α
    let m := (S.m t : ℝ)
    S.r j ^ (-(7 * D * S.capN (j + 8)) / 8) ≤
        Real.exp (-(7 * Real.log 3 / (8 * 1.33) * D * K.cSharp α * m ^ 2)) ∧
      Real.exp (-(7 * Real.log 3 / (8 * 1.33) * D * K.cSharp α * m ^ 2)) ≤
        Real.exp (-(100 * m ^ 2)) ∧
      9 * Real.exp (-(100 * m ^ 2)) ≤ (1 / 3) * Real.exp (-m ^ 2) := by
  dsimp only
  let D := (K.upsilon α : ℝ) * K.delta1 α
  let m := (S.m t : ℝ)
  let c := K.cSharp α
  have hD : 0 ≤ D := by
    have hb := (K.upsilon_bounds hd S.one_lt_alpha)
    dsimp only at hb
    exact (by positivity : 0 ≤ (4 * 10 ^ 5 : ℝ) * d).trans (hb.2.2.1.trans hb.2.1)
  have hc : 0 ≤ c := by
    have hb := (K.upsilon_bounds hd S.one_lt_alpha).1
    by_contra! hn
    exact (not_le_of_gt (by positivity : 0 < (10 : ℝ) ^ 5 * (65 : ℝ) ^ d))
      (hb.trans (mul_nonpos_of_nonneg_of_nonpos hD hn.le))
  have hm : 1 ≤ m := by
    dsimp [m]
    exact_mod_cast S.one_le_mBase.trans (base_le S t)
  have hlog : 1 ≤ Real.log 3 := Real.log_three_gt_d9.le.trans' (by norm_num)
  have hcap : c * m ≤ S.capN (j + 8) := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (m_mono S (show t ≤ j + 8 + 1 by omega))) hc).trans ?_
    exact Nat.le_ceil _
  have hj : m / 1.33 ≤ (S.m j : ℝ) := (div_le_iff₀ (by norm_num)).mpr
    (by simpa only [mul_comm] using (compare S hbase hjt htj).le)
  have hprod := mul_le_mul hj hcap (mul_nonneg hc (zero_le_one.trans hm)) (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos (by unfold ScaleParameters.r; positivity), ScaleParameters.r,
      Real.log_pow]
    apply Real.exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ (7 * Real.log 3 / 8) * D by positivity)
    change (S.m j : ℝ) * Real.log 3 * (-(7 * D * S.capN (j + 8)) / 8) ≤
      -(7 * Real.log 3 / (8 * 1.33) * D * c * m ^ 2)
    convert neg_le_neg he using 1 <;> ring
  · apply Real.exp_le_exp.mpr
    have hdc : (100000 : ℝ) ≤ D * c := by
      have hb : (10 : ℝ) ^ 5 * (65 : ℝ) ^ d ≤ D * c :=
        (K.upsilon_bounds hd S.one_lt_alpha).1
      exact (show (100000 : ℝ) ≤ (10 : ℝ) ^ 5 * (65 : ℝ) ^ d by
        norm_num only [show (10 : ℝ) ^ 5 = 100000 by norm_num]
        exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))).trans hb
    have hcoef : (100 : ℝ) ≤ 7 * Real.log 3 / (8 * 1.33) * (D * c) := calc
      _ ≤ 7 * 1 / (8 * 1.33) * 100000 := by norm_num
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by norm_num)) hdc (by norm_num) (by positivity)
    have hb := mul_le_mul_of_nonneg_right hcoef (sq_nonneg m)
    change -(7 * Real.log 3 / (8 * 1.33) * D * c * m ^ 2) ≤ -(100 * m ^ 2)
    linarith only [hb]
  · have hm2 : 1 ≤ m ^ 2 := one_le_pow₀ hm
    have he : Real.exp 99 ≤ Real.exp (99 * m ^ 2) :=
      Real.exp_le_exp.mpr (by linarith only [hm2])
    have h27 : (27 : ℝ) ≤ Real.exp (99 * m ^ 2) :=
      ((by norm_num : (27 : ℝ) ≤ 99 + 1).trans (Real.add_one_le_exp 99)).trans he
    have hb := mul_le_mul_of_nonneg_right h27 (Real.exp_nonneg (-(100 * m ^ 2)))
    rw [← Real.exp_add, show 99 * m ^ 2 + -(100 * m ^ 2) = -m ^ 2 by ring] at hb
    change 9 * Real.exp (-(100 * m ^ 2)) ≤ (1 / 3) * Real.exp (-m ^ 2)
    linarith only [hb]

open MeasureTheory

/-- Markov's inequality and the sum over the at most nine coincidence dates,
Section 14. The inputs are parts (ii) and (iii) as used there. -/
theorem coincidence_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : ScaleParameters K α) (hd : 3 ≤ d)
    (hbase : 40 ≤ S.mBase) (t : ℕ) (ht : 0 < t) (X : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (hX : ∀ j ∈ Finset.Icc (t - 9) (t - 1), Measurable (X j))
    (hXi : ∀ j ∈ Finset.Icc (t - 9) (t - 1), Integrable (X j) P)
    (hX0 : ∀ j ∈ Finset.Icc (t - 9) (t - 1), ∀ ω, 0 ≤ X j ω)
    (ha : ∀ j ∈ Finset.Icc (t - 9) (t - 1), 0 ≤ a j)
    (hmean : ∀ j ∈ Finset.Icc (t - 9) (t - 1), (∫ ω, X j ω ∂P) ≤
      (a j) ^ S.capN (j + 8) / (S.capN (j + 8)).factorial)
    (ha' : ∀ j ∈ Finset.Icc (t - 9) (t - 1),
      a j ≤ S.r j ^ (-(7 * ((K.upsilon α : ℝ) * K.delta1 α)) / 8)) :
    P.real (⋃ j ∈ Finset.Icc (t - 9) (t - 1), {ω | 1 ≤ X j ω}) ≤
      (1 / 3) * Real.exp (-(S.m t : ℝ) ^ 2) := by
  let J := Finset.Icc (t - 9) (t - 1)
  let D := (K.upsilon α : ℝ) * K.delta1 α
  let e := Real.exp (-(100 * (S.m t : ℝ) ^ 2))
  have hbound (j) (hj : j ∈ J) : P.real {ω | 1 ≤ X j ω} ≤ e := by
    let B := {ω | 1 ≤ X j ω}
    have hB : MeasurableSet B := measurableSet_le measurable_const (hX j hj)
    have hmarkov : P.real B ≤ ∫ ω, X j ω ∂P := by
      rw [← integral_indicator_one hB]
      apply integral_mono ((integrable_const _).indicator hB) (hXi j hj)
      intro ω
      by_cases hw : ω ∈ B
      · rw [Set.indicator_of_mem hw]
        exact hw
      · rw [Set.indicator_of_notMem hw]
        exact hX0 j hj ω
    let n := S.capN (j + 8)
    have hfac : (1 : ℝ) ≤ n.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have hr : 0 ≤ S.r j := by unfold ScaleParameters.r; positivity
    have hp : (S.r j ^ (-(7 * D) / 8)) ^ n =
        S.r j ^ (-(7 * D * n) / 8) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
      congr 1
      ring
    have hjt := Finset.mem_Icc.mp hj
    have h := coincidence_exponents S hd hbase t j (by omega) hjt.1
    calc
      _ ≤ ∫ ω, X j ω ∂P := hmarkov
      _ ≤ a j ^ n / n.factorial := hmean j hj
      _ ≤ a j ^ n := div_le_self (pow_nonneg (ha j hj) _) hfac
      _ ≤ (S.r j ^ (-(7 * D) / 8)) ^ n := pow_le_pow_left₀ (ha j hj) (ha' j hj) _
      _ = _ := hp
      _ ≤ e := h.1.trans h.2.1
  have hcard : J.card ≤ 9 := by
    dsimp [J]
    rw [Nat.card_Icc]
    omega
  have hlast := coincidence_exponents S hd hbase t (t - 1) (by omega) (by omega)
  calc
    _ ≤ ∑ j ∈ J, P.real {ω | 1 ≤ X j ω} := measureReal_biUnion_finset_le J _
    _ ≤ ∑ _ ∈ J, e := Finset.sum_le_sum hbound
    _ = (J.card : ℝ) * e := by simp
    _ ≤ 9 * e := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Real.exp_nonneg _)
    _ ≤ _ := hlast.2.2

end IsotropicDrift.SeparatedProb
end
