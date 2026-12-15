/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Group.LIntegral
public import PDEFoundation.Measure.BallVolume
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Young's convolution inequality

The finite Young exponents include the truncated kernel estimate in (E.3)
of the paper. The Hölder endpoint has output exponent infinity.
-/

public section

open MeasureTheory
open scoped ENNReal Convolution

namespace IsotropicDrift.Foundations.Potentials

private theorem lintegral_mul_rpow_weights {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : X → ℝ≥0∞} (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∫⁻ x, A x ^ a * B x ^ b ∂μ ≤ (∫⁻ x, A x ∂μ) ^ a * (∫⁻ x, B x ∂μ) ^ b := by
  rcases ha.eq_or_lt with ha | ha
  · have hb : b = 1 := by linarith
    simp [← ha, hb]
  rcases hb.eq_or_lt with hb | hb
  · have ha : a = 1 := by linarith
    simp [← hb, ha]
  have hc : a⁻¹.HolderConjugate b⁻¹ := by
    apply Real.holderConjugate_iff.mpr
    exact ⟨(one_lt_inv₀ ha).mpr (by linarith), by simpa only [inv_inv] using hab⟩
  simpa only [Pi.mul_apply, ← ENNReal.rpow_mul, mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne',
    ENNReal.rpow_one, one_div, inv_inv] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (hA.pow_const a) (hB.pow_const b)

private theorem lintegral_mul_rpow_three_weights {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B C : X → ℝ≥0∞} (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hC : AEMeasurable C μ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    ∫⁻ x, A x ^ a * (B x ^ b * C x ^ c) ∂μ ≤
      (∫⁻ x, A x ∂μ) ^ a * ((∫⁻ x, B x ∂μ) ^ b * (∫⁻ x, C x ∂μ) ^ c) := by
  by_cases h : b + c = 0
  · have ha' : a = 1 := by linarith
    have hb' : b = 0 := by linarith
    have hc' : c = 0 := by linarith
    simp [ha', hb', hc']
  have hpos : 0 < b + c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm h)
  have hbc : b / (b + c) + c / (b + c) = 1 := by rw [← add_div, div_self h]
  have hb' : b / (b + c) * (b + c) = b := div_mul_cancel₀ _ h
  have hc' : c / (b + c) * (b + c) = c := div_mul_cancel₀ _ h
  calc
    _ = ∫⁻ x, A x ^ a * (B x ^ (b / (b + c)) * C x ^ (c / (b + c))) ^ (b + c) ∂μ := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hpos.le, ← ENNReal.rpow_mul, hb', hc']
    _ ≤ (∫⁻ x, A x ∂μ) ^ a *
          (∫⁻ x, B x ^ (b / (b + c)) * C x ^ (c / (b + c)) ∂μ) ^ (b + c) :=
      lintegral_mul_rpow_weights hA ((hB.pow_const _).mul (hC.pow_const _))
        ha hpos.le (by linarith)
    _ ≤ _ := by
      refine (mul_le_mul_right (ENNReal.rpow_le_rpow
        (lintegral_mul_rpow_weights hB hC (div_nonneg hb hpos.le)
          (div_nonneg hc hpos.le) hbc) hpos.le) _).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, hb', hc']

private theorem lintegral_young_slice {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ)
    {p r q : ℝ} (hp : 0 < p) (hr : 0 < r) (hq : 0 < q)
    (hpq : p ≤ q) (hrq : r ≤ q) (hyoung : 1 / p + 1 / r = 1 + 1 / q) :
    (∫⁻ y, F y * G y ∂μ) ^ q ≤
      (∫⁻ y, F y ^ p * G y ^ r ∂μ) *
        ((∫⁻ y, F y ^ p ∂μ) ^ (q / p - 1) * (∫⁻ y, G y ^ r ∂μ) ^ (q / r - 1)) := by
  have ha : 0 ≤ 1 / q := by positivity
  have hb : 0 ≤ 1 / p - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le hp hpq)
  have hc : 0 ≤ 1 / r - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le hr hrq)
  have hp' : p * (1 / q) + p * (1 / p - 1 / q) = 1 := by field_simp; ring
  have hr' : r * (1 / q) + r * (1 / r - 1 / q) = 1 := by field_simp; ring
  have heq (u v : ℝ≥0∞) :
      (u ^ p * v ^ r) ^ (1 / q) *
          ((u ^ p) ^ (1 / p - 1 / q) * (v ^ r) ^ (1 / r - 1 / q)) = u * v := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha]
    simp only [← ENNReal.rpow_mul]
    rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hp.le ha)
      (mul_nonneg hp.le hb), ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr.le ha)
      (mul_nonneg hr.le hc), hp', hr', ENNReal.rpow_one, ENNReal.rpow_one]
  have h := lintegral_mul_rpow_three_weights ((hF.pow_const p).mul (hG.pow_const r))
    (hF.pow_const p) (hG.pow_const r) ha hb hc (by linarith)
  simp_rw [Pi.mul_apply, heq] at h
  have hp'' : (1 / p - 1 / q) * q = q / p - 1 := by field_simp
  have hr'' : (1 / r - 1 / q) * q = q / r - 1 := by field_simp
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one, hp'', hr''] using
      ENNReal.rpow_le_rpow h hq.le

private theorem eLpNorm_ofReal_eq {X E : Type*} [MeasurableSpace X] [TopologicalSpace E] [ENorm E]
    {μ : Measure X} {f : X → E} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Young's inequality for the absolute convolution majorant. This also bounds
integral operators whose kernels are dominated by translates of the given kernel. -/
theorem eLpNorm_lintegral_convolution_enorm_le {K : Type*} [NormedAddCommGroup K]
    {k : PDE.Vec d → K} {f : PDE.Vec d → E} {p r q : ℝ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 1 ≤ q) (hyoung : 1 / p + 1 / r = 1 + 1 / q)
    (hk : AEStronglyMeasurable k volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => ∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ) (ENNReal.ofReal q) volume ≤
      eLpNorm k (ENNReal.ofReal p) volume * eLpNorm f (ENNReal.ofReal r) volume := by
  let μ : Measure (PDE.Vec d) := volume
  let F : PDE.Vec d → ℝ≥0∞ := fun x => ‖k x‖ₑ
  let G : PDE.Vec d → ℝ≥0∞ := fun x => ‖f x‖ₑ
  let A := ∫⁻ y, F y ^ p ∂μ
  let B := ∫⁻ y, G y ^ r ∂μ
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hpq : p ≤ q := (one_div_le_one_div hq0 hp0).mp (by
    have := one_div_le_one_div_of_le zero_lt_one hr
    linarith)
  have hrq : r ≤ q := (one_div_le_one_div hq0 hr0).mp (by
    have := one_div_le_one_div_of_le zero_lt_one hp
    linarith)
  have hF : AEMeasurable F μ := hk.enorm
  have hG : AEMeasurable G μ := hf.enorm
  have hshift (x : PDE.Vec d) : ∫⁻ y, G (x - y) ^ r ∂μ = B :=
    (μ.measurePreserving_sub_left x).lintegral_comp_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding (fun y => G y ^ r)
  have hprod : AEMeasurable (fun z : PDE.Vec d × PDE.Vec d => F z.2 ^ p * G (z.1 - z.2) ^ r)
      (μ.prod μ) :=
    ((hF.pow_const p).comp_snd).mul ((hG.pow_const r).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant μ μ))
  have hTonelli : ∫⁻ x, ∫⁻ y, F y ^ p * G (x - y) ^ r ∂μ ∂μ = A * B := by
    rw [lintegral_lintegral_swap hprod]
    have hinner (y : PDE.Vec d) : ∫⁻ x, F y ^ p * G (x - y) ^ r ∂μ = F y ^ p * B := by
      have hm : AEMeasurable (fun x => G (x - y) ^ r) μ :=
        (hG.pow_const r).comp_quasiMeasurePreserving
          (measurePreserving_sub_right μ y).quasiMeasurePreserving
      rw [lintegral_const_mul'' _ hm]
      rw [lintegral_sub_right_eq_self (fun a => G a ^ r) y]
    simp_rw [hinner]
    exact lintegral_mul_const'' _ (hF.pow_const p)
  have hconv : AEMeasurable (fun x => ∫⁻ y, F y * G (x - y) ∂μ) μ :=
    (hF.comp_snd.mul (hG.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant μ μ))).lintegral_prod_right'
  rw [eLpNorm_ofReal_eq hconv.aestronglyMeasurable hq0, eLpNorm_ofReal_eq hk hp0,
    eLpNorm_ofReal_eq hf hr0]
  simp only [enorm_eq_self]
  change (∫⁻ x, (∫⁻ y, F y * G (x - y) ∂μ) ^ q ∂μ) ^ (1 / q) ≤ A ^ (1 / p) * B ^ (1 / r)
  have hmoment :
      ∫⁻ x, (∫⁻ y, F y * G (x - y) ∂μ) ^ q ∂μ ≤ (A * B) * (A ^ (q / p - 1) * B ^ (q / r - 1)) := by
    calc
      _ ≤ ∫⁻ x, (∫⁻ y, F y ^ p * G (x - y) ^ r ∂μ) *
          (A ^ (q / p - 1) * B ^ (q / r - 1)) ∂μ := by
        refine lintegral_mono fun x => ?_
        simpa only [Function.comp_apply, hshift] using lintegral_young_slice hF
          (hG.comp_quasiMeasurePreserving (μ.measurePreserving_sub_left x).quasiMeasurePreserving)
          hp0 hr0 hq0 hpq hrq hyoung
      _ = _ := by rw [lintegral_mul_const'' _ hprod.lintegral_prod_right', hTonelli]
  apply (ENNReal.rpow_le_rpow hmoment (by positivity)).trans_eq
  have hpr : 0 ≤ q / p - 1 := sub_nonneg.mpr ((le_div_iff₀ hp0).mpr (by simpa using hpq))
  have hrr : 0 ≤ q / r - 1 := sub_nonneg.mpr ((le_div_iff₀ hr0).mpr (by simpa using hrq))
  have hpa : (1 + (q / p - 1)) * (1 / q) = 1 / p := by field_simp; ring
  have hra : (1 + (q / r - 1)) * (1 / q) = 1 / r := by field_simp; ring
  rw [mul_mul_mul_comm,
    show A * A ^ (q / p - 1) = A ^ (1 + (q / p - 1)) by
      rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hpr, ENNReal.rpow_one],
    show B * B ^ (q / r - 1) = B ^ (1 + (q / r - 1)) by
      rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hrr, ENNReal.rpow_one],
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, hpa, hra]

variable [NormedSpace ℝ E]

/-- Young's inequality for a real kernel and a Banach-valued function on the library carrier.
The first input is measured in L^p, the second in L^r, and the output in L^q. -/
theorem eLpNorm_convolution_le {k : PDE.Vec d → ℝ} {f : PDE.Vec d → E} {p r q : ℝ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 1 ≤ q) (hyoung : 1 / p + 1 / r = 1 + 1 / q)
    (hk : AEStronglyMeasurable k volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (ENNReal.ofReal q) volume ≤
      eLpNorm k (ENNReal.ofReal p) volume * eLpNorm f (ENNReal.ofReal r) volume := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  refine (eLpNorm_mono_enorm (hk.convolution L hf) ?_).trans
    (eLpNorm_lintegral_convolution_enorm_le hp hr hq hyoung hk hf)
  intro x
  simpa only [L, convolution_lsmul, enorm_eq_self, enorm_smul] using
    (enorm_integral_le_lintegral_enorm (fun y => k y • f (x - y)))

/-- Young's inequality for an integrable scalar kernel, at every finite exponent at least one. -/
theorem eLpNorm_convolution_le_one {k : PDE.Vec d → ℝ} {f : PDE.Vec d → E} {p : ℝ}
    (hp : 1 ≤ p) (hk : Integrable k volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (ENNReal.ofReal p) volume ≤
      eLpNorm k 1 volume * eLpNorm f (ENNReal.ofReal p) volume := by
  simpa only [ENNReal.ofReal_one] using eLpNorm_convolution_le (p := 1)
    le_rfl hp hp (by simp) hk.aestronglyMeasurable hf

/-- Young's inequality with output exponent infinity and Hölder-conjugate inputs. -/
theorem eLpNorm_convolution_top_le {k : PDE.Vec d → ℝ} {f : PDE.Vec d → E}
    {p r : ℝ≥0∞} [p.HolderConjugate r]
    (hk : AEStronglyMeasurable k volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) ⊤ volume ≤
      eLpNorm k p volume * eLpNorm f r volume := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  rw [eLpNorm_exponent_top (hk.convolution L hf)]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [] with x
  apply (enorm_convolution_le (p := p) (q := r) L hk hf x).trans
  rw [mul_assoc]
  have hL : ‖L‖ₑ ≤ 1 := ContinuousLinearMap.opENorm_lsmul_le
  simpa only [one_mul] using mul_le_mul_left hL (eLpNorm k p volume * eLpNorm f r volume)

end IsotropicDrift.Foundations.Potentials
