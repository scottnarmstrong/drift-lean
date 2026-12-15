/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Exponential upper tails and positive moments -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations

private theorem eq_zero_of_le_exp_neg {m : ℝ≥0∞}
    (h : ∀ t : ℝ, 1 ≤ t → m ≤ ENNReal.ofReal (Real.exp (-t))) : m = 0 := by
  apply le_antisymm _ bot_le
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (Real.exp (-t))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  exact ge_of_tendsto ht ((eventually_ge_atTop 1).mono fun t ht => h t ht)

private theorem intervalIntegral_moment_kernel {p y : ℝ} (hp : 1 ≤ p) :
    (∫ t in 0..y, p * t ^ (p - 1)) = y ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith only [hp0])),
    sub_add_cancel, Real.zero_rpow hp0.ne', sub_zero, mul_div_cancel₀ _ hp0.ne']

private theorem tail_kernel_le {p A t : ℝ} (hp : 1 ≤ p) (hA : 0 < A) (ht : 0 < t) :
    t ^ (p - 1) * Real.exp (-(t / A)) ≤
      (p * A) ^ (p - 1) * Real.exp (-(p * A)⁻¹ * t) := by
  have hq : 0 < p * A := mul_pos (zero_lt_one.trans_le hp) hA
  have hlog := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos ht hq)) (sub_nonneg.mpr hp)
  rw [Real.log_div ht.ne' hq.ne'] at hlog
  rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos hq, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  have he : (t / (p * A) - 1) * (p - 1) - t / A =
      -(p * A)⁻¹ * t - (p - 1) := by
    field_simp [hA.ne', hq.ne', (zero_lt_one.trans_le hp).ne']
    ring
  linarith only [hlog, he, sub_nonneg.mpr hp]

private theorem lintegral_moment_kernel_Ioc {p q : ℝ} (hp : 1 ≤ p) (hq : 0 ≤ q) :
    (∫⁻ t in Ioc 0 q, ENNReal.ofReal (p * t ^ (p - 1))) = ENNReal.ofReal (q ^ p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hc : Continuous (fun t : ℝ => p * t ^ (p - 1)) :=
    continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hp))
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 q)] (fun t => p * t ^ (p - 1)) := by
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioc] with t ht
    exact mul_nonneg hp0 (Real.rpow_nonneg (le_of_lt ht.1) _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hnonneg, ← intervalIntegral.integral_of_le hq, intervalIntegral_moment_kernel hp]

private theorem lintegral_moment_kernel_exp_Ioi {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) :
    (∫⁻ t in Ioi q, ENNReal.ofReal (p * q ^ (p - 1) * Real.exp (-q⁻¹ * t))) =
      ENNReal.ofReal (p * Real.exp (-1) * q ^ p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hcoef : 0 ≤ p * q ^ (p - 1) := mul_nonneg hp0 (Real.rpow_nonneg hq.le _)
  have hneg : -q⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hq)
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Ioi hneg q).const_mul _) (ae_of_all _ fun _ =>
      mul_nonneg hcoef (Real.exp_pos _).le), integral_const_mul, integral_exp_mul_Ioi hneg]
  have he : -q⁻¹ * q = -1 := by rw [neg_mul, inv_mul_cancel₀ hq.ne']
  rw [he, neg_div_neg_eq, div_inv_eq_mul]
  congr 1
  calc
    _ = p * Real.exp (-1) * (q ^ (p - 1) * q) := by ring
    _ = _ := by rw [← Real.rpow_add_one hq.ne', sub_add_cancel]

private theorem lintegral_real_rpow_le_of_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (hYn : ∀ ω, 0 ≤ Y ω) {A : ℝ} (hA : 0 < A)
    (h : ∀ t : ℝ, 1 ≤ t → P {ω | t * A < Y ω} ≤ ENNReal.ofReal (Real.exp (-t)))
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P) ≤ ENNReal.ofReal (((1 + Real.exp (-1)) * p * A) ^ p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  -- Above this cutoff, the tail hypothesis applies at t / A.
  let q := p * A
  have hq : 0 < q := mul_pos (zero_lt_one.trans_le hp) hA
  have hc : Continuous (fun t : ℝ => p * t ^ (p - 1)) :=
    continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hp))
  have hl := lintegral_comp_eq_lintegral_meas_lt_mul P (ae_of_all _ hYn) hY
    (fun t _ => hc.intervalIntegrable 0 t) (g := fun t => p * t ^ (p - 1)) (by
      filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht
      exact mul_nonneg hp0 (Real.rpow_nonneg (le_of_lt ht) _))
  simp_rw [intervalIntegral_moment_kernel hp] at hl
  rw [hl, ← Ioc_union_Ioi_eq_Ioi hq.le]
  apply (lintegral_union_le _ _ _).trans
  have hleft : (∫⁻ t in Ioc 0 q, P {ω | t < Y ω} * ENNReal.ofReal (p * t ^ (p - 1))) ≤
      ENNReal.ofReal (q ^ p) := by
    rw [← lintegral_moment_kernel_Ioc hp hq.le]
    exact lintegral_mono fun _ => mul_le_of_le_one_left' prob_le_one
  have hright : (∫⁻ t in Ioi q, P {ω | t < Y ω} * ENNReal.ofReal (p * t ^ (p - 1))) ≤
      ENNReal.ofReal (p * Real.exp (-1) * q ^ p) := by
    rw [← lintegral_moment_kernel_exp_Ioi hp hq]
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hq.trans ht
    have ht1 : 1 ≤ t / A := (le_div_iff₀ hA).mpr
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hp hA.le).trans ht.le)
    have htail := h (t / A) ht1
    rw [div_mul_cancel₀ _ hA.ne'] at htail
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(t / A))) * ENNReal.ofReal (p * t ^ (p - 1)) :=
        mul_le_mul_of_nonneg_right htail bot_le
      _ = ENNReal.ofReal (p * (t ^ (p - 1) * Real.exp (-(t / A)))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (tail_kernel_le hp hA ht0) hp0)
  refine (add_le_add hleft hright).trans ?_
  have hqpow := Real.rpow_nonneg hq.le p
  have hexp := (Real.exp_pos (-1)).le
  rw [← ENNReal.ofReal_add hqpow (mul_nonneg (mul_nonneg hp0 hexp) hqpow)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (1 + Real.exp (-1)) * p * A = (1 + Real.exp (-1)) * q by ring,
    Real.mul_rpow (add_nonneg zero_le_one hexp) hq.le, ← one_add_mul]
  exact mul_le_mul_of_nonneg_right
    (one_add_mul_self_le_rpow_one_add ((show (-1 : ℝ) ≤ 0 by norm_num).trans hexp) hp) hqpow

/-- The linear moment bound with coefficient `1 + exp (-1)`, obtained by splitting
the tail integral at `p * A`. -/
theorem lintegral_rpow_le_of_tail_one_add_exp_neg_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞}
    (hX : AEMeasurable X P) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * A) < X ω} ≤ ENNReal.ofReal (Real.exp (-t)))
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, X ω ^ p ∂P) ^ p⁻¹ ≤ ENNReal.ofReal ((1 + Real.exp (-1)) * p * A) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases hA.eq_or_lt with hA | hA
  · subst A
    have hz : P {ω | 0 < X ω} = 0 :=
      eq_zero_of_le_exp_neg (fun t ht => by simpa only [mul_zero, ENNReal.ofReal_zero] using h t ht)
    have hae : ∀ᵐ ω ∂P, X ω = 0 := by
      rw [ae_iff]
      simpa only [pos_iff_ne_zero] using hz
    rw [lintegral_congr_ae (hae.mono fun ω hω => by rw [hω, ENNReal.zero_rpow_of_pos hp0])]
    simp [ENNReal.zero_rpow_of_pos (inv_pos.mpr hp0)]
  · have hz : P {ω | X ω = ⊤} = 0 := by
      refine eq_zero_of_le_exp_neg fun t ht => (measure_mono ?_).trans (h t ht)
      intro ω hω
      change ENNReal.ofReal (t * A) < X ω
      rw [show X ω = ⊤ from hω]
      exact ENNReal.ofReal_lt_top
    have hae : ∀ᵐ ω ∂P, X ω ≠ ⊤ := by
      rw [ae_iff]
      simpa only [not_not] using hz
    have htail : ∀ t : ℝ, 1 ≤ t → P {ω | t * A < (X ω).toReal} ≤ ENNReal.ofReal (Real.exp (-t)) := by
      intro t ht
      refine (measure_mono ?_).trans (h t ht)
      intro ω hω
      have hnonneg := mul_nonneg (zero_le_one.trans ht) hA.le
      have hlt := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hnonneg hω)).mpr hω
      exact hlt.trans_le ENNReal.ofReal_toReal_le
    apply (ENNReal.rpow_inv_le_iff hp0).mpr
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
    refine le_trans (lintegral_congr_ae (hae.mono fun ω hω => ?_)).le
      (lintegral_real_rpow_le_of_tail hX.ennreal_toReal (fun _ => ENNReal.toReal_nonneg) hA htail hp)
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le, ENNReal.ofReal_toReal hω]

theorem lintegral_rpow_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞}
    (hX : AEMeasurable X P) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * A) < X ω} ≤ ENNReal.ofReal (Real.exp (-t)))
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, X ω ^ p ∂P) ^ p⁻¹ ≤ ENNReal.ofReal (2 * p * A) := by
  refine (lintegral_rpow_le_of_tail_one_add_exp_neg_one hX hA h hp).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have he := Real.exp_le_one_iff.mpr (show (-1 : ℝ) ≤ 0 by norm_num)
  have hcoef : 1 + Real.exp (-1) ≤ 2 := by linarith only [he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (zero_le_one.trans hp)) hA

theorem tail_of_lintegral_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞}
    (hX : AEMeasurable X P) {A : ℝ} (hA : 0 < A) {D : ℝ} (hD : 1 ≤ D)
    (h : ∀ p : ℝ, D ≤ p → (∫⁻ ω, X ω ^ p ∂P) ^ p⁻¹ ≤ ENNReal.ofReal (p * A)) :
    ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * (Real.exp 1 * D * A)) < X ω} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  intro t ht
  let p := D * t
  have hDp : D ≤ p := le_mul_of_one_le_right (zero_le_one.trans hD) ht
  have hp : 0 < p := zero_lt_one.trans_le (hD.trans hDp)
  let c := ENNReal.ofReal (p * A)
  let e := ENNReal.ofReal (Real.exp 1)
  have hpos : 0 < e * c := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    (ENNReal.ofReal_pos.mpr (mul_pos hp hA)).ne'
  have hfin : e * c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hm : (e * c) ^ p * P {ω | e * c < X ω} ≤ c ^ p := by
    refine le_trans ?_ ((ENNReal.rpow_inv_le_iff hp).mp (h p hDp))
    refine le_trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le)
      (mul_meas_ge_le_lintegral₀ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hX)
        ((e * c) ^ p))
    exact fun ω hω => (ENNReal.rpow_lt_rpow (show e * c < X ω from hω) hp).le
  have hcancel : P {ω | e * c < X ω} ≤ ENNReal.ofReal (Real.exp (-p)) := by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.rpow_pos_of_nonneg hpos hp.le).ne'
      (ENNReal.rpow_ne_top_of_nonneg hp.le hfin)).mp
    have hexp : e ^ p * ENNReal.ofReal (Real.exp (-p)) = 1 := by
      dsimp [e]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp.le,
        Real.exp_one_rpow p, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
    refine hm.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_right_comm, hexp, one_mul]
  have hscale : ENNReal.ofReal (t * (Real.exp 1 * D * A)) = e * c := by
    dsimp [e, c, p]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    ring
  rw [hscale]
  refine hcancel.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_)))
  exact le_mul_of_one_le_left (zero_le_one.trans ht) hD

end IsotropicDrift.Foundations
