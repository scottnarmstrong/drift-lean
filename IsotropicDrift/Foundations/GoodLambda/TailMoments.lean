/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import PDEFoundation.Measure.CappedENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Integrating the distribution inequality with a finite cap -/

public section

namespace IsotropicDrift.GoodLambda

open PDE MeasureTheory Set
open scoped ENNReal NNReal

private theorem moment_le_of_tail_le {α : Type*} [MeasurableSpace α]
    (μ ν ρ : Measure α) {u v w : α → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hw : Measurable w) (hu₀ : ∀ x, 0 ≤ u x) (hv₀ : ∀ x, 0 ≤ v x)
    (hw₀ : ∀ x, 0 ≤ w x) {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) (K : ℝ≥0∞)
    (hdist : ∀ t : ℝ, 0 < t → L ≤ t →
      μ {x | t < u x} ≤ K * ν {x | t < v x} + ρ {x | t < w x}) :
    (∫⁻ x, ENNReal.ofReal (u x ^ p) ∂μ) ≤
      ENNReal.ofReal (L ^ p) * μ univ +
        K * (∫⁻ x, ENNReal.ofReal (v x ^ p) ∂ν) +
        ∫⁻ x, ENNReal.ofReal (w x ^ p) ∂ρ := by
  let T (η : Measure α) (g : α → ℝ) (t : ℝ) :=
    η {x | t < g x} * ENNReal.ofReal (t ^ (p - 1))
  have hT (η : Measure α) (g : α → ℝ) : Measurable (T η g) := by
    apply Measurable.mul _ (by fun_prop)
    exact Antitone.measurable (fun _ _ hab => measure_mono (fun _ h => hab.trans_lt h))
  have hbound (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      T μ u t ≤ T μ (fun _ => L) t + K * T ν v t + T ρ w t := by
    by_cases h : L ≤ t
    · have h' := mul_le_mul_left (hdist t ht h) (ENNReal.ofReal (t ^ (p - 1)))
      rw [add_mul, mul_assoc] at h'
      exact h'.trans (add_le_add (le_add_left le_rfl) le_rfl)
    · have hset : {x : α | t < L} = univ := eq_univ_of_forall fun _ => lt_of_not_ge h
      have hb : μ {x | t < u x} ≤ μ {x : α | t < L} := by rw [hset]; exact measure_mono (subset_univ _)
      exact (mul_le_mul_left hb _).trans ((le_add_right le_rfl).trans (le_add_right le_rfl))
  have hlayer (η : Measure α) (g : α → ℝ) (hm : Measurable g) (hn : ∀ x, 0 ≤ g x) :
      (∫⁻ x, ENNReal.ofReal (g x ^ p) ∂η) =
        ENNReal.ofReal p * ∫⁻ t in Ioi 0, T η g t :=
    lintegral_rpow_eq_lintegral_meas_lt_mul η (ae_of_all _ hn) hm.aemeasurable hp
  have hI := setLIntegral_mono' (μ := volume) measurableSet_Ioi hbound
  rw [lintegral_add_right _ (hT ρ w), lintegral_add_left (hT μ _) _,
    lintegral_const_mul _ (hT ν v)] at hI
  have hl : ENNReal.ofReal (L ^ p) * μ univ =
      ENNReal.ofReal p * ∫⁻ t in Ioi 0, T μ (fun _ => L) t := by
    simpa only [lintegral_const] using hlayer μ (fun _ => L) measurable_const (fun _ => hL)
  rw [hlayer μ u hu hu₀, hlayer ν v hv hv₀, hlayer ρ w hw hw₀, hl]
  refine (mul_le_mul_right hI (ENNReal.ofReal p)).trans_eq ?_
  rw [mul_add, mul_add]
  ac_rfl

private theorem capped_scaled_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : α → ℝ≥0∞) (A S : ℝ≥0) (hA : 0 < A) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal ((cappedENNReal (F x) S / (A : ℝ)) ^ p) ∂μ) =
      (ENNReal.ofReal ((A : ℝ) ^ p))⁻¹ *
        ∫⁻ x, (min (F x) (S : ℝ≥0∞)) ^ p ∂μ := by
  have hAr : 0 < (A : ℝ) := hA
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos hAr p)).ne')]
  apply lintegral_congr
  intro x
  rw [Real.div_rpow (cappedENNReal_nonneg _ _) hAr.le, div_eq_mul_inv,
    ENNReal.ofReal_mul (Real.rpow_nonneg (cappedENNReal_nonneg _ _) _),
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hAr _),
    ← ENNReal.ofReal_rpow_of_nonneg (cappedENNReal_nonneg _ _) hp.le, ofReal_cappedENNReal, mul_comm]

/-- Integrating the distribution inequality, Section 8.
This is the finite cap step before bounding the forcing maximal moment.
The measures are the three ball restrictions in the printed application. -/
theorem capped_moment_le_of_distribution {α : Type*} [MeasurableSpace α]
    (μ ν ρ : Measure α) (N M : α → ℝ≥0∞) (hN : Measurable N) (hM : Measurable M)
    (A gamma L S : ℝ≥0) (hA : 1 ≤ A) (hg : 0 < gamma) {p : ℝ} (hp : 0 < p) (K : ℝ≥0∞)
    (hdist : ∀ t : ℝ, 0 < t → (L : ℝ) ≤ t →
      μ {x | ENNReal.ofReal ((A : ℝ) * t) < N x} ≤
        K * ν {x | ENNReal.ofReal t < N x} +
          ρ {x | ENNReal.ofReal ((gamma : ℝ) * t) < M x}) :
    (∫⁻ x, (min (N x) (S : ℝ≥0∞)) ^ p ∂μ) ≤
      ENNReal.ofReal (((A : ℝ) * L) ^ p) * μ univ +
        (ENNReal.ofReal ((A : ℝ) ^ p) * K) * (∫⁻ x, (min (N x) (S : ℝ≥0∞)) ^ p ∂ν) +
        (ENNReal.ofReal ((A : ℝ) ^ p) * (ENNReal.ofReal ((gamma : ℝ) ^ p))⁻¹) *
          ∫⁻ x, (M x) ^ p ∂ρ := by
  let u := fun x => cappedENNReal (N x) S / (A : ℝ)
  let v := fun x => cappedENNReal (N x) (S / A)
  let w := fun x => cappedENNReal (M x) (gamma * (S / A)) / (gamma : ℝ)
  have ha : 0 < A := zero_lt_one.trans_le hA
  have har : 0 < (A : ℝ) := ha
  have hgr : 0 < (gamma : ℝ) := hg
  have htail (t : ℝ) (ht : 0 < t) (hLt : (L : ℝ) ≤ t) :
      μ {x | t < u x} ≤ K * ν {x | t < v x} + ρ {x | t < w x} := by
    have hu (x : α) : t < u x ↔ ENNReal.ofReal ((A : ℝ) * t) < N x ∧ t < ((S / A : ℝ≥0) : ℝ) := by
      dsimp only [u]
      rw [lt_div_iff₀ har, mul_comm t, lt_cappedENNReal_iff (mul_nonneg har.le ht.le)]
      rw [NNReal.coe_div, lt_div_iff₀ har, mul_comm t]
    by_cases hs : t < ((S / A : ℝ≥0) : ℝ)
    · have hu' : {x | t < u x} = {x | ENNReal.ofReal ((A : ℝ) * t) < N x} :=
        Set.ext fun x => (hu x).trans (and_iff_left hs)
      have hv' : {x | t < v x} = {x | ENNReal.ofReal t < N x} :=
        Set.ext fun _ => (lt_cappedENNReal_iff ht.le).trans (and_iff_left hs)
      have hw' : {x | t < w x} = {x | ENNReal.ofReal ((gamma : ℝ) * t) < M x} := by
        ext x
        change t < cappedENNReal (M x) (gamma * (S / A)) / (gamma : ℝ) ↔ _
        rw [lt_div_iff₀ hgr, mul_comm t, lt_cappedENNReal_iff (mul_nonneg hgr.le ht.le)]
        exact and_iff_left (mul_lt_mul_of_pos_left hs hgr)
      rw [hu', hv', hw']
      exact hdist t ht hLt
    · have he : {x | t < u x} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hs ((hu x).mp hx).2
      rw [he, measure_empty]
      exact bot_le
  have hi := moment_le_of_tail_le μ ν ρ ((hN.cappedENNReal S).div_const (A : ℝ))
    (hN.cappedENNReal (S / A)) ((hM.cappedENNReal (gamma * (S / A))).div_const (gamma : ℝ))
    (fun x => div_nonneg (cappedENNReal_nonneg (N x) S) har.le)
    (fun x => cappedENNReal_nonneg (N x) (S / A))
    (fun x => div_nonneg (cappedENNReal_nonneg (M x) (gamma * (S / A))) hgr.le)
    hp L.coe_nonneg K htail
  rw [capped_scaled_moment μ N A S ha hp,
    capped_scaled_moment ρ M gamma (gamma * (S / A)) hg hp] at hi
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (cappedENNReal_nonneg _ _) hp.le, ofReal_cappedENNReal] at hi
  let a := ENNReal.ofReal ((A : ℝ) ^ p)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos har p)).ne'
  have hS : S / A ≤ S := by
    rw [div_le_iff₀ ha]
    exact (by simpa only [mul_one] using mul_le_mul_right hA S)
  have hcap : (∫⁻ x, min (N x) ((S / A : ℝ≥0) : ℝ≥0∞) ^ p ∂ν) ≤
      ∫⁻ x, min (N x) (S : ℝ≥0∞) ^ p ∂ν :=
    lintegral_mono fun x => ENNReal.rpow_le_rpow (min_le_min le_rfl (ENNReal.coe_le_coe.mpr hS)) hp.le
  have hMcap : (∫⁻ x, min (M x) ((gamma * (S / A) : ℝ≥0) : ℝ≥0∞) ^ p ∂ρ) ≤
      ∫⁻ x, (M x) ^ p ∂ρ :=
    lintegral_mono fun x => ENNReal.rpow_le_rpow (min_le_left _ _) hp.le
  have hi' := mul_le_mul_right hi a
  change a * (a⁻¹ * _) ≤ _ at hi'
  rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 ENNReal.ofReal_ne_top, one_mul,
    mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hi'
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg har.le _), ← Real.mul_rpow har.le L.coe_nonneg] at hi'
  exact hi'.trans (add_le_add (add_le_add le_rfl (mul_le_mul_right hcap _))
    (mul_le_mul_right hMcap _))

end IsotropicDrift.GoodLambda
