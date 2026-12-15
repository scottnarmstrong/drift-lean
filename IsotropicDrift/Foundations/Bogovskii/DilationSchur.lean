/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.AffineVolume
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Weighted (L^2) estimate for the dilated frequencies

For the first derivatives of the operators in Section 2 of an earlier version and
Section 4 of an earlier version. This is the positive-kernel estimate in Duran,
arXiv:1103.3718, Lemma 2.4, with both weights written explicitly.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem lintegral_weighted_sq_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {w g : X → ℝ≥0∞} (hw : Measurable w) (hg : Measurable g) :
    (∫⁻ x, w x * g x ∂μ) ^ 2 ≤ (∫⁻ x, w x ∂μ) * ∫⁻ x, w x * g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity w)
    Real.HolderConjugate.two_two measurable_const.aemeasurable hg.aemeasurable
      (f := fun _ => 1)
  simp only [Pi.mul_apply, one_mul, ENNReal.rpow_two, one_pow] at h
  have h' := pow_le_pow_left' h 2
  have hs (a : ℝ≥0∞) : (a ^ (2⁻¹ : ℝ)) ^ 2 = a := by
    simpa only [Nat.cast_ofNat] using
      ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) a
  simpa only [lintegral_withDensity_eq_lintegral_mul μ hw hg,
    lintegral_withDensity_eq_lintegral_mul μ hw (hg.pow_const (2 : ℕ)),
    lintegral_withDensity_eq_lintegral_mul μ hw measurable_const, Pi.mul_apply, mul_one, mul_pow,
    one_div, hs] using h'

private theorem lintegral_smul_vec {d : ℕ} {g : Vec d → ℝ≥0∞}
    (hg : Measurable g) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, g (r • x)) = ENNReal.ofReal ((r ^ d)⁻¹) * ∫⁻ y, g y := by
  have hm : Measurable (fun x : Vec d => r • x) := by fun_prop
  rw [← lintegral_map hg hm, Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure]
  congr 2
  rw [Module.finrank_fin_fun, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]

/-- An (L^2) Schur bound for the average of dilations (x mapsto (1-s)x).
The second weight includes the Jacobian of the frequency dilation. -/
theorem lintegral_sq_dilationAverage_le {d : ℕ} {T : Set ℝ} (hT : MeasurableSet T)
    (hs : T ⊆ Iio 1) {w : ℝ → Vec d → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) {g : Vec d → ℝ≥0∞} (hg : Measurable g)
    {A B : ℝ≥0∞}
    (hA : ∀ x, (∫⁻ s in T, w s x) ≤ A)
    (hB : ∀ y, (∫⁻ s in T, ENNReal.ofReal (((1 - s) ^ d)⁻¹) *
      w s ((1 - s)⁻¹ • y)) ≤ B) :
    (∫⁻ x, (∫⁻ s in T, w s x * g ((1 - s) • x)) ^ 2) ≤
      A * B * ∫⁻ y, g y ^ 2 := by
  let μ : Measure ℝ := volume.restrict T
  let J (s : ℝ) := ENNReal.ofReal (((1 - s) ^ d)⁻¹)
  have hw₁ (x : Vec d) : Measurable (fun s => w s x) :=
    hw.comp (measurable_id.prodMk measurable_const)
  have hw₂ (s : ℝ) : Measurable (w s) :=
    hw.comp (measurable_const.prodMk measurable_id)
  have hJ : Measurable (fun q : ℝ × Vec d => J q.1 * w q.1 ((1 - q.1)⁻¹ • q.2)) := by
    have hmap : Measurable (fun q : ℝ × Vec d => (q.1, (1 - q.1)⁻¹ • q.2)) := by fun_prop
    exact (show Measurable (J ∘ Prod.fst) by unfold J; fun_prop).mul (hw.comp hmap)
  have hg' : Measurable (fun q : ℝ × Vec d => g ((1 - q.1) • q.2)) :=
    hg.comp (by fun_prop)
  have hprod : Measurable (fun q : ℝ × Vec d => w q.1 q.2 * g ((1 - q.1) • q.2) ^ 2) :=
    hw.mul (hg'.pow_const _)
  have hslice (s : ℝ) (hst : s ∈ T) :
      (∫⁻ x, w s x * g ((1 - s) • x) ^ 2) =
        ∫⁻ y, (J s * w s ((1 - s)⁻¹ • y)) * g y ^ 2 := by
    have hr := sub_pos.mpr (hs hst)
    have hm : Measurable (fun y : Vec d => w s ((1 - s)⁻¹ • y) * g y ^ 2) :=
      ((hw₂ s).comp (by fun_prop)).mul (hg.pow_const _)
    have hx (x : Vec d) : (1 - s)⁻¹ • ((1 - s) • x) = x := by
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    simp_rw [mul_assoc (J s)]
    rw [lintegral_const_mul _ hm]
    simpa only [hx] using lintegral_smul_vec hm hr
  calc
    _ ≤ ∫⁻ x, A * ∫⁻ s in T, w s x * g ((1 - s) • x) ^ 2 := by
      apply lintegral_mono
      intro x
      exact (lintegral_weighted_sq_le μ (hw₁ x) (hg.comp (by fun_prop))).trans
        (mul_le_mul_left (hA x) _)
    _ = A * ∫⁻ s in T, ∫⁻ x, w s x * g ((1 - s) • x) ^ 2 := by
      rw [lintegral_const_mul'' _ hprod.aemeasurable.lintegral_prod_left',
        ← lintegral_lintegral_swap hprod.aemeasurable]
    _ = A * ∫⁻ s in T, ∫⁻ y, (J s * w s ((1 - s)⁻¹ • y)) * g y ^ 2 := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hT] with s hst using hslice s hst
    _ = A * ∫⁻ y, (∫⁻ s in T, J s * w s ((1 - s)⁻¹ • y)) * g y ^ 2 := by
      rw [lintegral_lintegral_swap
        (hJ.mul ((hg.pow_const (2 : ℕ)).comp measurable_snd)).aemeasurable]
      have hj (y : Vec d) : Measurable (fun s => J s * w s ((1 - s)⁻¹ • y)) :=
        hJ.comp (measurable_id.prodMk measurable_const)
      simp_rw [lintegral_mul_const _ (hj _)]
    _ ≤ _ := by
      rw [mul_assoc, ← lintegral_const_mul B (hg.pow_const (2 : ℕ))]
      exact mul_le_mul_right (lintegral_mono fun y => mul_le_mul_left (hB y) _) _

private theorem lintegral_invSq_weight_le_one {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ s in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (a / (1 + s * a) ^ 2)) ≤ 1 := by
  have hI : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hpos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) : 0 < 1 + s * a :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.1 ha)
  have hcont : ContinuousOn (fun s : ℝ => a / (1 + s * a) ^ 2) (Icc 0 (1 / 2)) := by
    apply continuousOn_const.div (by fun_prop)
    exact fun s hs => pow_ne_zero _ (hpos s hs).ne'
  have hint : IntervalIntegrable (fun s : ℝ => a / (1 + s * a) ^ 2) volume 0 (1 / 2) :=
    hcont.intervalIntegrable_of_Icc hI
  have hderiv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) (1 / 2)) :
      HasDerivAt (fun t : ℝ => -(1 + t * a)⁻¹) (a / (1 + s * a) ^ 2) s := by
    have h : HasDerivAt (fun t : ℝ => 1 + t * a) a s := by
      simpa only [id_eq, one_mul] using (((hasDerivAt_id s).mul_const a).const_add 1)
    have h' := (h.inv (hpos s (uIcc_of_le hI ▸ hs)).ne').neg
    have h_eq : (-(fun x : ℝ => 1 + x * a)⁻¹) = (fun x : ℝ => -(1 + x * a)⁻¹) := rfl
    rw [h_eq] at h'
    simpa only [neg_div, neg_neg] using h'
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1]
  · rw [← intervalIntegral.integral_of_le hI,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    refine ENNReal.ofReal_le_one.mpr ?_
    simp only [zero_mul, add_zero, inv_one, sub_neg_eq_add]
    linarith only [inv_nonneg.mpr (hpos (1 / 2) ⟨hI, le_rfl⟩).le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    exact div_nonneg ha (sq_nonneg _)

private noncomputable def frequencyWeight {d : ℕ} (i : Fin d) (s : ℝ) (x : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (|x i| / (1 + s * |x i|) ^ 2)

private theorem frequencyWeight_dilate_le {d : ℕ} (i : Fin d) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) (y : Vec d) :
    ENNReal.ofReal (((1 - s) ^ d)⁻¹) * frequencyWeight i s ((1 - s)⁻¹ • y) ≤
      (2 : ℝ≥0∞) ^ (d + 1) * frequencyWeight i s y := by
  have hs₀ : 0 ≤ s := hs.1.le
  have hs₂ : s ≤ 1 / 2 := hs.2
  have hr : 0 < 1 - s := by linarith only [hs₂]
  have hinv₁ : 1 ≤ (1 - s)⁻¹ := one_le_inv_iff₀.mpr ⟨hr, by linarith only [hs₀]⟩
  have hinv₂ : (1 - s)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hr).2 (by linarith only [hs₂])
  have hJ : ENNReal.ofReal (((1 - s) ^ d)⁻¹) ≤ (2 : ℝ≥0∞) ^ d := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ← inv_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hinv₂ _)
  have hW : frequencyWeight i s ((1 - s)⁻¹ • y) ≤ 2 * frequencyWeight i s y := by
    unfold frequencyWeight
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    have hden : 1 + s * |y i| ≤ 1 + s * ((1 - s)⁻¹ * |y i|) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (abs_nonneg _) hinv₁) hs₀) 1
    simp only [← mul_div_assoc]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right hinv₂ (abs_nonneg (y i))) (by positivity)
      (pow_le_pow_left₀ (by positivity) hden _)
  rw [pow_succ, mul_assoc]
  exact mul_le_mul' hJ hW

/-- The decay profile for the Fourier derivative has a uniform (L^2)
bound on the first half of the affine path, including all time truncations
in that half. -/
theorem lintegral_sq_frequencyAverage_le {d : ℕ} (i : Fin d)
    {T : Set ℝ} (hT : MeasurableSet T) (hs : T ⊆ Ioc (0 : ℝ) (1 / 2))
    {g : Vec d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, (∫⁻ s in T, ENNReal.ofReal (|x i| / (1 + s * |x i|) ^ 2) *
      g ((1 - s) • x)) ^ 2) ≤ (2 : ℝ≥0∞) ^ (d + 1) * ∫⁻ y, g y ^ 2 := by
  have hw : Measurable (Function.uncurry (frequencyWeight i)) := by
    unfold Function.uncurry frequencyWeight
    fun_prop
  have hlo : T ⊆ Iio (1 : ℝ) := fun _ h => (hs h).2.trans_lt (by norm_num)
  have hA (x : Vec d) : (∫⁻ s in T, frequencyWeight i s x) ≤ 1 :=
    (lintegral_mono_set hs).trans (lintegral_invSq_weight_le_one (abs_nonneg _))
  have hB (y : Vec d) :
      (∫⁻ s in T, ENNReal.ofReal (((1 - s) ^ d)⁻¹) * frequencyWeight i s ((1 - s)⁻¹ • y)) ≤
        (2 : ℝ≥0∞) ^ (d + 1) := by
    calc
      _ ≤ ∫⁻ s in T, (2 : ℝ≥0∞) ^ (d + 1) * frequencyWeight i s y := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hT] with s ht
        exact frequencyWeight_dilate_le i (hs ht) y
      _ ≤ _ := by
        have hmeas : Measurable (fun s => frequencyWeight i s y) :=
          hw.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_const_mul _ hmeas]
        simpa only [mul_one] using mul_le_mul_right (hA y) ((2 : ℝ≥0∞) ^ (d + 1))
  simpa only [frequencyWeight, one_mul] using
    lintegral_sq_dilationAverage_le hT hlo hw hg hA hB

/-- On the second half, a spatial dilation by time stays bounded away
from zero, so averaging these dilations on (L^2) costs at most the
largest Jacobian factor times the squared length of the time set. -/
theorem lintegral_sq_average_smul_le {d : ℕ} {T : Set ℝ} (hT : MeasurableSet T)
    (hs : T ⊆ Ici (1 / 2 : ℝ)) {g : Vec d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, (∫⁻ s in T, g (s • x)) ^ 2) ≤
      (volume T) ^ 2 * (2 : ℝ≥0∞) ^ d * ∫⁻ x, g x ^ 2 := by
  let μ : Measure ℝ := volume.restrict T
  have hprod : Measurable (fun q : ℝ × Vec d => g (q.1 • q.2) ^ 2) := by fun_prop
  have hpoint (x : Vec d) : (∫⁻ s in T, g (s • x)) ^ 2 ≤
      volume T * ∫⁻ s in T, g (s • x) ^ 2 := by
    have hm : Measurable (fun s : ℝ => g (s • x)) := by fun_prop
    simpa only [one_mul, lintegral_const, Measure.restrict_apply_univ, mul_one, μ] using
      lintegral_weighted_sq_le μ (w := fun _ => 1) measurable_const hm
  have hslice (s : ℝ) (hst : s ∈ T) :
      (∫⁻ x : Vec d, g (s • x) ^ 2) ≤ (2 : ℝ≥0∞) ^ d * ∫⁻ x, g x ^ 2 := by
    have hs₂ : 1 / 2 ≤ s := hs hst
    have hs₀ : 0 < s := by linarith
    rw [lintegral_smul_vec (hg.pow_const (2 : ℕ)) hs₀]
    have hinv : s⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hs₀).2 (by linarith)
    apply mul_le_mul_left _ _
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ← inv_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.mpr hs₀.le) hinv _)
  calc
    _ ≤ ∫⁻ x, volume T * ∫⁻ s in T, g (s • x) ^ 2 := lintegral_mono hpoint
    _ = volume T * ∫⁻ s in T, ∫⁻ x, g (s • x) ^ 2 := by
      rw [lintegral_const_mul'' _ hprod.aemeasurable.lintegral_prod_left',
        ← lintegral_lintegral_swap hprod.aemeasurable]
    _ ≤ volume T * ∫⁻ _ in T, (2 : ℝ≥0∞) ^ d * ∫⁻ x, g x ^ 2 := by
      apply mul_le_mul_right _ _
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hT] with s hst using hslice s hst
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, pow_two]
      ac_rfl

end IsotropicDrift.Foundations.Bogovskii
