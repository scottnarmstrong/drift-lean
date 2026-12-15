/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.LowTailMoment
import PDEFoundation.Measure.WeightedSuperlevelLayercake

/-!
# Strong estimates from a split distribution inequality

The Calderón–Zygmund argument uses the (L^1) distribution bound
on the large part of the input and the (L^2) bound on the small part.
This module integrates the resulting inequality for (1<q<2).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

private theorem lintegral_high_tail_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    {q : ℝ} (hq : 1 < q) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 2)) *
      ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) =
        ENNReal.ofReal (q - 1)⁻¹ * ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ := by
  have hp : 0 < q - 1 := sub_pos.mpr hq
  have h := PDE.weighted_superlevel_layercake μ f hf.aestronglyMeasurable f hf.aemeasurable hfn hq
  have hpow (x : α) : ENNReal.ofReal (f x) * ENNReal.ofReal (f x ^ (q - 1)) =
      ENNReal.ofReal (f x ^ q) := by
    rw [← ENNReal.ofReal_mul (hfn x)]
    congr 1
    calc
      _ = f x ^ (1 : ℝ) * f x ^ (q - 1) := by rw [Real.rpow_one]
      _ = f x ^ q := by
        rw [← Real.rpow_add_of_nonneg (hfn x) zero_le_one hp.le, show 1 + (q - 1) = q by ring]
  simp_rw [abs_of_nonneg (hfn _), hpow] at h
  have h' : ENNReal.ofReal (q - 1) * (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (q - 2)) * ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) =
        ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ := by
    rw [← h]
    congr 1
    exact lintegral_congr fun _ => mul_comm _ _
  rw [← h', ENNReal.ofReal_inv_of_pos hp, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, one_mul]

private theorem measurable_lintegral_sublevel {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {f : α → ℝ} (hf : Measurable f) {g : α → ℝ≥0∞}
    (hg : Measurable g) :
    Measurable (fun t : ℝ => ∫⁻ x in {x | f x ≤ t}, g x ∂μ) := by
  have h : Measurable (fun p : ℝ × α => if f p.2 ≤ p.1 then g p.2 else 0) :=
    Measurable.ite (measurableSet_le (hf.comp measurable_snd) measurable_fst)
      (hg.comp measurable_snd) measurable_const
  convert h.lintegral_prod_right' (ν := μ) using 1
  funext t
  rw [← lintegral_indicator (measurableSet_le hf measurable_const)]
  rfl

private theorem measurable_lintegral_superlevel {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {f : α → ℝ} (hf : Measurable f) {g : α → ℝ≥0∞}
    (hg : Measurable g) :
    Measurable (fun t : ℝ => ∫⁻ x in {x | t < f x}, g x ∂μ) := by
  have h : Measurable (fun p : ℝ × α => if p.1 < f p.2 then g p.2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_fst (hf.comp measurable_snd))
      (hg.comp measurable_snd) measurable_const
  convert h.lintegral_prod_right' (ν := μ) using 1
  funext t
  rw [← lintegral_indicator (measurableSet_lt measurable_const hf)]
  rfl

/-- Integrating the linear high tail and the quadratic low tail gives a
strong moment bound between exponents one and two. The data and observation
measures may differ. -/
theorem lintegral_rpow_le_of_split_distribution {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (ν : Measure β)
    {f : α → ℝ} {g : β → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    {q : ℝ} (hq : 1 < q) (hq₂ : q < 2) (A B : ℝ≥0∞)
    (hD : ∀ t : ℝ, 0 < t → ν {x | t < g x} ≤
      A * ENNReal.ofReal t⁻¹ * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) +
      B * ENNReal.ofReal (t ^ 2)⁻¹ * (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x ^ 2) ∂μ)) :
    (∫⁻ x, ENNReal.ofReal (g x ^ q) ∂ν) ≤
      (ENNReal.ofReal q * (A * ENNReal.ofReal (q - 1)⁻¹ + B * ENNReal.ofReal (2 - q)⁻¹)) *
        ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ := by
  let high : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (q - 2)) *
    ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ
  let low : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (q - 3)) *
    ∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x ^ 2) ∂μ
  have hh : Measurable high :=
    (measurable_id.pow_const _).ennreal_ofReal.mul (measurable_lintegral_superlevel μ hf hf.ennreal_ofReal)
  have hl : Measurable low :=
    (measurable_id.pow_const _).ennreal_ofReal.mul
      (measurable_lintegral_sublevel μ hf (hf.pow_const (2 : ℕ)).ennreal_ofReal)
  have hstep (t : ℝ) (ht : 0 < t) :
      ν {x | t < g x} * ENNReal.ofReal (t ^ (q - 1)) ≤ A * high t + B * low t := by
    refine (mul_le_mul_left (hD t ht) _).trans_eq ?_
    have hs (n : ℕ) :
        ENNReal.ofReal (t ^ n)⁻¹ * ENNReal.ofReal (t ^ (q - 1)) =
          ENNReal.ofReal (t ^ ((q - 1) - n)) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg ht.le n)),
        ← div_eq_inv_mul, ← Real.rpow_natCast, ← Real.rpow_sub ht]
    have h₁ := hs 1
    have h₂ := hs 2
    rw [pow_one, Nat.cast_one, show q - 1 - 1 = q - 2 by ring] at h₁
    rw [Nat.cast_ofNat, show q - 1 - 2 = q - 3 by ring] at h₂
    simp only [add_mul, high, low]
    have hrot (a b c d : ℝ≥0∞) : (a * b * c) * d = a * ((b * d) * c) := by ac_rfl
    rw [hrot, hrot, h₁, h₂]
  have hq₀ := zero_lt_one.trans hq
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul ν (ae_of_all _ hgn) hg.aemeasurable hq₀]
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), A * high t + B * low t :=
      setLIntegral_mono' measurableSet_Ioi (fun t ht => hstep t ht)
    _ = _ := by
      have ha : Measurable (fun t => A * high t) := measurable_const.mul hh
      rw [lintegral_add_left ha (fun t => B * low t), lintegral_const_mul _ hh,
        lintegral_const_mul _ hl]
      change A * (∫⁻ t in Ioi (0 : ℝ), high t) + B * (∫⁻ t in Ioi (0 : ℝ), low t) = _
      rw [show (∫⁻ t in Ioi (0 : ℝ), high t) = _ from lintegral_high_tail_moment μ hf hfn hq,
        show (∫⁻ t in Ioi (0 : ℝ), low t) = _ from lintegral_low_tail_moment μ hf hfn hq hq₂]
      rw [← mul_assoc, ← mul_assoc, ← add_mul]

end IsotropicDrift.Foundations.DeRham
