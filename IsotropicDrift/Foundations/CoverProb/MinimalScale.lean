/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Minimal scales defined by dyadic failures

The construction and tail summation in Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open MeasureTheory Set
open scoped ENNReal

/-- The supremum in Section 15, with dyadic D = 2^j.
The empty supremum is zero, and both scales are infinite on the exceptional null set. -/
@[expose] noncomputable def failureScale {Ω : Type*} (R₀ : ℝ) (bad : Set Ω)
    (A : ℕ → Set Ω) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact if ω ∈ bad then ∞ else
    max (ENNReal.ofReal R₀) (⨆ j : ℕ,
      if R₀ ≤ (2 : ℝ) ^ j ∧ ω ∉ A j then ENNReal.ofReal (2 * (2 : ℝ) ^ j) else 0)

/-- The minimal scale is measurable and bounded below by R₀ (Section 15).
The measurability of each A is the event input in the paper, using H1 and H3
(Section 3). -/
theorem measurable_failureScale {Ω : Type*} [MeasurableSpace Ω] (R₀ : ℝ)
    {bad : Set Ω} (hbad : MeasurableSet bad) {A : ℕ → Set Ω}
    (hA : ∀ j, MeasurableSet (A j)) :
    Measurable (failureScale R₀ bad A) ∧ ∀ ω, ENNReal.ofReal R₀ ≤ failureScale R₀ bad A ω := by
  classical
  unfold failureScale
  constructor
  · apply Measurable.ite hbad measurable_const
    apply measurable_const.max
    apply Measurable.iSup
    intro j
    by_cases h : R₀ ≤ (2 : ℝ) ^ j
    · simpa only [h, true_and, Set.mem_compl_iff] using
        (Measurable.ite (hA j).compl measurable_const measurable_const :
          Measurable (fun ω => if ω ∈ (A j)ᶜ then ENNReal.ofReal (2 * (2 : ℝ) ^ j) else 0))
    · simp only [h, false_and, ite_false]
      exact measurable_const
  · intro ω
    split
    · exact le_top
    · exact le_max_left _ _

/-- Union bound over the dyadic failures with D > R/2 (Section 15).
The exceptional set from the paper has measure zero. -/
theorem measure_failureScale_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {bad : Set Ω} (hbad : P bad = 0) (A : ℕ → Set Ω) {R₀ R : ℝ}
    (hR₀ : R₀ ≤ R) :
    P {ω | ENNReal.ofReal R < failureScale R₀ bad A ω} ≤
      ∑' j : ℕ, if R₀ ≤ (2 : ℝ) ^ j ∧ R / 2 < (2 : ℝ) ^ j then P (A j)ᶜ else 0 := by
  classical
  let E : ℕ → Set Ω := fun j =>
    if R₀ ≤ (2 : ℝ) ^ j ∧ R / 2 < (2 : ℝ) ^ j then (A j)ᶜ else ∅
  have hs : {ω | ENNReal.ofReal R < failureScale R₀ bad A ω} ⊆ bad ∪ ⋃ j, E j := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inl hb
    right
    simp only [mem_ofPred_eq, failureScale, hb, ite_false, lt_max_iff] at hω
    have h := hω.resolve_left (not_lt_of_ge (ENNReal.ofReal_le_ofReal hR₀))
    obtain ⟨j, hj⟩ := lt_iSup_iff.mp h
    split at hj
    next hD =>
      have hr : R < 2 * (2 : ℝ) ^ j := by
        by_contra! hn
        exact hj.not_ge (ENNReal.ofReal_le_ofReal hn)
      have hj' : R₀ ≤ (2 : ℝ) ^ j ∧ R / 2 < (2 : ℝ) ^ j :=
        ⟨hD.1, (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by rwa [mul_comm])⟩
      exact mem_iUnion.2 ⟨j, by simpa only [E, ite_eq_left hj', Set.mem_compl_iff] using hD.2⟩
    next => exact (not_lt_zero hj).elim
  calc
    _ ≤ P bad + P (⋃ j, E j) := (measure_mono hs).trans (measure_union_le _ _)
    _ ≤ _ := by
      rw [hbad, zero_add]
      refine (measure_iUnion_le _).trans_eq ?_
      congr 1
      ext j
      dsimp [E]
      split <;> simp_all only [measure_empty]

private theorem failureScale_mono {Ω : Type*} (R₀ : ℝ) (bad : Set Ω)
    {A B : ℕ → Set Ω} (h : ∀ j, B j ⊆ A j) (ω : Ω) :
    failureScale R₀ bad A ω ≤ failureScale R₀ bad B ω := by
  classical
  simp only [failureScale]
  split
  · exact le_rfl
  apply max_le_max le_rfl
  apply iSup_mono
  intro j
  split
  next ha =>
    have hb : R₀ ≤ (2 : ℝ) ^ j ∧ ω ∉ B j := ⟨ha.1, fun hm => ha.2 (h j hm)⟩
    rw [ite_eq_left hb]
  next => exact zero_le

private theorem tsum_dyadic_tail_le {R R₀ : ℝ} (f : ℕ → ℝ≥0∞) (g : ℕ → ℝ≥0∞)
    (h : ∀ j₀, R / 2 < (2 : ℝ) ^ j₀ → ∀ n, R₀ ≤ (2 : ℝ) ^ (j₀ + n) →
      f (j₀ + n) ≤ g n) :
    (∑' j : ℕ, if R₀ ≤ (2 : ℝ) ^ j ∧ R / 2 < (2 : ℝ) ^ j then f j else 0) ≤ ∑' n, g n := by
  classical
  have hex : ∃ j : ℕ, R / 2 < (2 : ℝ) ^ j :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop
      (R / 2)).exists
  let j₀ := Nat.find hex
  have hj₀ : R / 2 < (2 : ℝ) ^ j₀ := Nat.find_spec hex
  let H : ℕ → ℝ≥0∞ := fun j =>
    if R₀ ≤ (2 : ℝ) ^ j ∧ R / 2 < (2 : ℝ) ^ j then f j else 0
  let e : ℕ ≃ {j : ℕ // j₀ ≤ j} :=
    ⟨fun n => ⟨j₀ + n, Nat.le_add_right _ _⟩, fun j => j.1 - j₀,
      fun n => Nat.add_sub_cancel_left _ _, fun j => Subtype.ext (Nat.add_sub_of_le j.property)⟩
  have hzero j (hj : ¬j₀ ≤ j) : H j = 0 := by
    apply ite_eq_right
    intro hh
    exact hj (Nat.find_min' hex hh.2)
  change (∑' j, H j) ≤ _
  calc
    _ = ∑' j : {j : ℕ // j₀ ≤ j}, H j := by
      change _ = ∑' j : ↑(Ici j₀), H j
      rw [tsum_subtype]
      congr 1
      ext j
      by_cases hj : j₀ ≤ j
      · exact (indicator_of_mem hj H).symm
      · rw [indicator_of_notMem (show j ∉ Ici j₀ from hj), hzero j hj]
    _ = ∑' n, H (j₀ + n) := (e.tsum_eq fun j => H j).symm
    _ ≤ _ := ENNReal.tsum_le_tsum fun n => by
      dsimp only [H]
      split
      next hn => exact h j₀ hj₀ n hn.1
      next => exact zero_le

private theorem gaussian_dyadic {c R : ℝ} (hc : 0 ≤ c) (hR : 4 ≤ R)
    {j : ℕ} (hj : R / 2 < (2 : ℝ) ^ j) (n : ℕ) :
    Real.exp (-c * Real.log ((2 : ℝ) ^ (j + n)) ^ 2) ≤
      Real.exp (-(c / 4) * (Real.log R)^2) * (Real.exp (-c * (Real.log 2)^2)) ^ n := by
  have hRp : 0 < R := by linarith only [hR]
  have hlog : Real.log (R / 2) ≤ Real.log ((2 : ℝ) ^ j) :=
    Real.log_le_log (by positivity) hj.le
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h₄ : 2 * Real.log 2 ≤ Real.log R := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hR
    rwa [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h
  have hhalf : Real.log R / 2 ≤ Real.log ((2 : ℝ) ^ j) := by
    rw [Real.log_div hRp.ne' (by norm_num)] at hlog
    linarith only [hlog, h₄]
  rw [pow_add, Real.log_mul (by positivity) (by positivity), Real.log_pow (x := 2) (n := n),
    ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq := pow_le_pow_left₀ (show 0 ≤ Real.log R / 2 by linarith only [h₄, h₂]) hhalf 2
  have hcross : 0 ≤ Real.log ((2 : ℝ) ^ j) * ((n : ℝ) * Real.log 2) :=
    mul_nonneg (Real.log_nonneg (one_le_pow₀ (by norm_num))) (by positivity)
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (show n ≤ n ^ 2 by
    cases n <;> simp only [Nat.zero_le, pow_two]
    exact Nat.le_mul_self _)
  have hn' := mul_le_mul_of_nonneg_right hn (sq_nonneg (Real.log 2))
  calc
    _ ≤ -c * ((Real.log R / 2)^2 + (n : ℝ) * (Real.log 2)^2) :=
      mul_le_mul_of_nonpos_left (by nlinarith only [hsq, hcross, hn']) (neg_nonpos.mpr hc)
    _ = _ := by ring

private theorem polynomial_dyadic {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    {j : ℕ} (hj : R / 2 < (2 : ℝ) ^ j) (n : ℕ) :
    ((2 : ℝ) ^ (j + n)) ^ (-s) ≤ ((2 : ℝ) ^ s * R ^ (-s)) * ((2 : ℝ) ^ (-s)) ^ n := by
  rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
  have hcomm : (((2 : ℝ) ^ n) ^ (-s)) = ((2 : ℝ) ^ (-s)) ^ n := by
    rw [← Real.rpow_natCast (x := 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (n : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hcomm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (R / 2) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) hj.le (neg_nonpos.mpr hs.le)
    _ = _ := by
      rw [Real.div_rpow hR.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
        mul_comm]

private theorem sum_dyadic_of_geom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : ℕ → Set Ω) {bad : Set Ω} (hbad : P bad = 0) {R₀ R a b : ℝ}
    (hR : R₀ ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb₁ : b < 1)
    (h : ∀ j₀, R / 2 < (2 : ℝ) ^ j₀ → ∀ n, R₀ ≤ (2 : ℝ) ^ (j₀ + n) →
      P (A (j₀ + n))ᶜ ≤ ENNReal.ofReal (a * b ^ n)) :
    P {ω | ENNReal.ofReal R < failureScale R₀ bad A ω} ≤ ENNReal.ofReal (a / (1 - b)) := by
  refine (measure_failureScale_gt hbad A hR).trans ((tsum_dyadic_tail_le _ _ h).trans_eq ?_)
  have hg := (hasSum_geometric_of_lt_one hb hb₁).mul_left a
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg ha (pow_nonneg hb n)) hg.summable,
    hg.tsum_eq, div_eq_mul_inv]

/-- The two minimal scales and the tails of Section 15.
A is the event with the logarithmic mark threshold and no concentration test.
B is the event with threshold zero and the concentration test.
The two failure bounds are those preceding the dyadic summation in the paper. -/
theorem minimal_scale_tails {d : ℕ} (hd : 3 ≤ d) {R₀ C₀ c₀ : ℝ}
    (hR₀ : 4 ≤ R₀) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {bad : Set Ω}, MeasurableSet bad → P bad = 0 →
        ∀ (A B : ℕ → Set Ω), (∀ j, MeasurableSet (A j)) → (∀ j, MeasurableSet (B j)) →
        (∀ j, B j ⊆ A j) →
        (∀ j, R₀ ≤ (2 : ℝ) ^ j →
          P (A j)ᶜ ≤ ENNReal.ofReal (C₀ * Real.exp (-c₀ * (Real.log ((2 : ℝ) ^ j))^2))) →
        (∀ j, R₀ ≤ (2 : ℝ) ^ j →
          P (B j)ᶜ ≤ ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ (-(11999 * d : ℝ)))) →
        Measurable (failureScale R₀ bad A) ∧ Measurable (failureScale R₀ bad B) ∧
        (∀ ω, ENNReal.ofReal R₀ ≤ failureScale R₀ bad A ω ∧
          failureScale R₀ bad A ω ≤ failureScale R₀ bad B ω) ∧
        ∀ R : ℝ, 1 ≤ R →
          P {ω | ENNReal.ofReal R < failureScale R₀ bad A ω} ≤
              ENNReal.ofReal (C * Real.exp (-c * (Real.log R)^2)) ∧
          P {ω | ENNReal.ofReal R < failureScale R₀ bad B ω} ≤
              ENNReal.ofReal (C * R ^ (-(10000 * d : ℝ))) := by
  let c := c₀ / 4
  let s : ℝ := 11999 * d
  let t : ℝ := 10000 * d
  let u := Real.exp (-c₀ * (Real.log 2)^2)
  let v := (2 : ℝ) ^ (-s)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by dsimp [s]; linarith only [hd']
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hts : t ≤ s := by dsimp [s, t]; linarith only [hd']
  have hlog₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hc : 0 < c := by positivity
  have hu : u < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hc₀)
    (sq_pos_of_pos hlog₂))
  have hv : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)
  let Cg := C₀ / (1 - u)
  let Cp := (C₀ * (2 : ℝ) ^ s) / (1 - v)
  let C := max (max Cg Cp) (max (Real.exp (c * (Real.log R₀)^2)) (R₀ ^ t))
  have hCg : Cg ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCp : Cp ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCe : Real.exp (c * (Real.log R₀)^2) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCr : R₀ ^ t ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, c, (Real.exp_pos _).trans_le hCe, hc, ?_⟩
  intro Ω _ P _ bad hbad hb₀ A B hA hB hBA hAg hBp
  obtain ⟨hAm, hAl⟩ := measurable_failureScale R₀ hbad hA
  refine ⟨hAm, (measurable_failureScale R₀ hbad hB).1,
    fun ω => ⟨hAl ω, failureScale_mono R₀ bad hBA ω⟩, ?_⟩
  intro R hR
  have hRp : 0 < R := zero_lt_one.trans_le hR
  by_cases hbig : R₀ ≤ R
  · have hg := sum_dyadic_of_geom A hb₀ hbig
      (a := C₀ * Real.exp (-c * (Real.log R)^2)) (b := u) (by positivity)
      (Real.exp_nonneg _) hu (fun j hj n hn => (hAg _ hn).trans <|
        ENNReal.ofReal_le_ofReal (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (gaussian_dyadic hc₀.le (hR₀.trans hbig) hj n) hC₀.le))
    have hp := sum_dyadic_of_geom B hb₀ hbig
      (a := C₀ * ((2 : ℝ)^s * R ^ (-s))) (b := v) (by positivity)
      (Real.rpow_nonneg (by norm_num) _) hv (fun j hj n hn => (hBp _ hn).trans <|
        ENNReal.ofReal_le_ofReal (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (polynomial_dyadic hs hRp hj n) hC₀.le))
    constructor
    · refine hg.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hCg (Real.exp_nonneg _)
    · refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← mul_assoc, mul_div_right_comm]
      exact mul_le_mul hCp (Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hts))
        (Real.rpow_nonneg hRp.le _) ((Real.exp_pos _).trans_le hCe).le
  · have hRlog := Real.log_le_log hRp (le_of_not_ge hbig)
    have hRlog' := Real.log_nonneg hR
    constructor
    · refine (prob_le_one (μ := P)).trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      calc
        1 = Real.exp (c * (Real.log R)^2) * Real.exp (-c * (Real.log R)^2) := by
          rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRlog' hRlog _) hc.le)).trans
            hCe) (Real.exp_nonneg _)
    · refine (prob_le_one (μ := P)).trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      calc
        1 = R ^ t * R ^ (-t) := by rw [← Real.rpow_add hRp, add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow hRp.le (le_of_not_ge hbig) ht).trans hCr)
          (Real.rpow_nonneg hRp.le _)

end IsotropicDrift.CoverProb
