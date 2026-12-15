/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineFourierTail
public import IsotropicDrift.Foundations.Bogovskii.SmoothAffineAverage

/-!
# Spatial (L^2) bound for the first half of the affine average

For the differentiated operators in Section 2 of an earlier version and
Section 4 of an earlier version. Plancherel transfers the frequency bound to
the classical gradient of the smooth-data integral.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The quadratic nonnegative norm integral equals the square of the (L²) seminorm. -/
theorem lintegral_enorm_sq_eq_eLpNorm_sq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {f : X → E} {μ : Measure X} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  have h (a : ℝ≥0∞) : (a ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) = a := by
    simpa only [Nat.cast_ofNat] using ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) a
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div, h]

/-- A compact smooth density gives a uniform (L^2) first-half
gradient estimate for compact smooth data. This is the differentiated
half containing the singular endpoint. -/
theorem eLpNorm_classicalGradient_affineAverage_firstHalf_le {d : ℕ} {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (i : Fin d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {T : Set ℝ}, MeasurableSet T →
      T ⊆ Ioc 0 (1 / 2) → ∀ {a : ℝ → ℝ}, Measurable a → IntegrableOn a T →
      (∀ s ∈ T, |a s| ≤ 1) → ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f →
      HasCompactSupport f → eLpNorm (fun x => classicalGradient (affineAverage T a f θ) x i)
        2 volume ≤ C * eLpNorm f 2 volume := by
  obtain ⟨K, hKtop, hK⟩ := lintegral_sq_enorm_smul_affineFourier_le hθ hθc i
  let c := ENNReal.ofReal (2 * Real.pi)
  let C := (c ^ 2 * K) ^ (2⁻¹ : ℝ)
  have hC2 : C ^ 2 = c ^ 2 * K := by
    simpa only [C, Nat.cast_ofNat] using
      ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) (c ^ 2 * K)
  have hCtop : C ≠ ⊤ := by
    have htop : C ^ (2 : ℕ) ≠ ⊤ := hC2.symm ▸
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hKtop
    exact (ENNReal.pow_ne_top_iff.mp htop).resolve_right (by decide)
  refine ⟨C, hCtop, ?_⟩
  intro T hT hThalf a hameas hai ha f hf hfc
  have hθi : Integrable θ volume := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  let H := affineAverage T a f θ
  let G := fun x => classicalGradient H x i
  have hTc : T ⊆ Ioc (0 : ℝ) 1 := fun x h => ⟨(hThalf h).1, (hThalf h).2.trans (by norm_num)⟩
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    contDiff_affineAverage_of_le_half hameas hai hT hThalf hf hfc hθ.continuous.measurable hθi
  have hHc : HasCompactSupport H := hasCompactSupport_affineAverage hfc hθc hT hTc a
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := by
    simpa only [G, classicalGradient_apply] using
      (hH.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (contDiff_const (c := basisVec i))
  have hGc : HasCompactSupport G := hHc.fderiv_apply (𝕜 := ℝ) (basisVec i)
  have hGi : Integrable G volume := hG.continuous.integrable_of_hasCompactSupport hGc
  have hL (ξ : Vec d) :
      ‖affineFourier G ξ‖ₑ = c * ‖ξ i • affineFourier H ξ‖ₑ := by
    have hH₁ : ContDiff ℝ 1 H := hH.of_le (by simp)
    rw [show affineFourier G ξ = _ from affineFourier_classicalGradient hH₁ hHc i ξ]
    simp only [← ofReal_norm, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg Real.pi_pos.le, mul_assoc,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have hQ : eLpNorm G 2 volume ^ 2 ≤ (C * eLpNorm f 2 volume) ^ 2 := by
    rw [← eLpNorm_affineFourier_eq hG hGc, ← eLpNorm_affineFourier_eq hf hfc,
      ← lintegral_enorm_sq_eq_eLpNorm_sq (continuous_affineFourier hGi).aestronglyMeasurable,
      mul_pow, hC2,
      ← lintegral_enorm_sq_eq_eLpNorm_sq (continuous_affineFourier hfi).aestronglyMeasurable]
    simp_rw [hL, mul_pow]
    have hHi : Integrable H volume :=
      integrable_affineAverage hf.continuous.measurable hfi hθ.continuous.measurable hθi hT
        (fun _ hs => (hTc hs).1) hameas hai
    have hm : Measurable (fun ξ : Vec d => ‖ξ i • affineFourier H ξ‖ₑ ^ 2) := by
      have hc := continuous_affineFourier hHi
      fun_prop
    rw [lintegral_const_mul _ hm, mul_assoc]
    exact mul_le_mul_right (hK hT hThalf hameas hai ha hf.continuous.measurable hfi) _
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  simpa only [ENNReal.rpow_two] using hQ

private theorem lintegral_sq_affineFourier_eq {d : ℕ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    (∫⁻ ξ, ‖affineFourier f ξ‖ₑ ^ 2) = eLpNorm f 2 volume ^ 2 := by
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  rw [lintegral_enorm_sq_eq_eLpNorm_sq (continuous_affineFourier hfi).aestronglyMeasurable,
    eLpNorm_affineFourier_eq hf hfc]

/-- The second half of the affine gradient estimate costs the (L^1)
norm of the source and the (L^2) norm of the derivative of the density. -/
theorem eLpNorm_classicalGradient_affineAverage_secondHalf_le {d : ℕ}
    {T : Set ℝ} (hT : MeasurableSet T) (hs : T ⊆ Ioc (1 / 2) 1)
    {a : ℝ → ℝ} (hameas : Measurable a) (hai : IntegrableOn a T)
    (ha : ∀ s ∈ T, |a s| ≤ 1) {f θ : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (i : Fin d) :
    eLpNorm (fun x => classicalGradient (affineAverage T a f θ) x i) 2 volume ≤
      ((2 : ℝ≥0∞) ^ (d + 2)) ^ (2⁻¹ : ℝ) *
        eLpNorm (fun x => classicalGradient θ x i) 2 volume * eLpNorm f 1 volume := by
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  let H := affineAverage T a f θ
  let G := fun x => classicalGradient H x i
  let J := fun x => classicalGradient θ x i
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    contDiff_affineAverage_of_half_le hameas hai hT (fun _ ht => (hs ht).1.le)
      hf.continuous.measurable hfi hθ hθc
  have hHc : HasCompactSupport H := hasCompactSupport_affineAverage hfc hθc hT
    (hs.trans (Ioc_subset_Ioc_left (by norm_num))) a
  have hG : ContDiff ℝ (⊤ : ℕ∞) G :=
    (hH.fderiv_right (by simp)).clm_apply (contDiff_const (c := basisVec i))
  have hGc : HasCompactSupport G := hHc.fderiv_apply (𝕜 := ℝ) (basisVec i)
  have hJ : ContDiff ℝ (⊤ : ℕ∞) J :=
    (hθ.fderiv_right (by simp)).clm_apply (contDiff_const (c := basisVec i))
  have hJc : HasCompactSupport J := hθc.fderiv_apply (𝕜 := ℝ) (basisVec i)
  have h₁ : ENNReal.ofReal (∫ x, ‖f x‖) = eLpNorm f 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm hfi.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hfi.norm (ae_of_all _ fun _ => norm_nonneg _)]
    simp only [ofReal_norm]
  have h₂ := lintegral_sq_enorm_mul_affineFourier_secondHalf_le hT hs hameas hai ha
    hf.continuous.measurable hfi hθ₁ hθc i
  have hH₁ : ContDiff ℝ 1 H := hH.of_le (by simp)
  change (∫⁻ ξ, ‖((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I * affineFourier H ξ‖ₑ ^ 2) ≤
    (2 : ℝ≥0∞) ^ (d + 2) * ENNReal.ofReal (∫ x, ‖f x‖) ^ 2 * ∫⁻ ξ, ‖affineFourier J ξ‖ₑ ^ 2 at h₂
  simp_rw [← affineFourier_classicalGradient hH₁ hHc i] at h₂
  rw [lintegral_sq_affineFourier_eq hG hGc, lintegral_sq_affineFourier_eq hJ hJc, h₁] at h₂
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow, mul_pow]
  have hsquare : (((2 : ℝ≥0∞) ^ (d + 2)) ^ (2⁻¹ : ℝ)) ^ 2 = (2 : ℝ≥0∞) ^ (d + 2) := by
    simpa only [Nat.cast_ofNat] using
      ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) ((2 : ℝ≥0∞) ^ (d + 2))
  rw [hsquare]
  exact h₂.trans_eq (by dsimp only [J]; ring)

/-- The full affine average of two compact smooth densities is smooth. -/
theorem contDiff_affineAverage_Ioc {d : ℕ}
    {a : ℝ → ℝ} (ha : Measurable a) (hai : IntegrableOn a (Ioc 0 1))
    {f θ : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) :
    ContDiff ℝ (⊤ : ℕ∞) (affineAverage (Ioc 0 1) a f θ) := by
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hθi : Integrable θ volume := hθ.continuous.integrable_of_hasCompactSupport hθc
  rw [affineAverage_eq_add_halves ha hai hf hfc hθ hθc]
  exact (contDiff_affineAverage_of_le_half ha
    (hai.mono_set (Ioc_subset_Ioc le_rfl (by norm_num))) measurableSet_Ioc (Subset.rfl)
    hf hfc hθ.continuous.measurable hθi).add
    (contDiff_affineAverage_of_half_le ha
      (hai.mono_set (Ioc_subset_Ioc_left (by norm_num))) measurableSet_Ioc (fun _ hs => hs.1.le)
      hf.continuous.measurable hfi hθ hθc)

/-- Uniform coordinate derivative bounds for the full affine average.
The (L^1) term becomes an (L^2) bound on a fixed bounded solve domain. -/
theorem eLpNorm_classicalGradient_affineAverage_Ioc_le {d : ℕ}
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (i : Fin d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {a : ℝ → ℝ}, Measurable a → IntegrableOn a (Ioc 0 1) →
      (∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) →
      ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      eLpNorm (fun x => classicalGradient (affineAverage (Ioc 0 1) a f θ) x i) 2 volume ≤
        C * (eLpNorm f 2 volume + eLpNorm f 1 volume) := by
  obtain ⟨C, hC, hbound⟩ := eLpNorm_classicalGradient_affineAverage_firstHalf_le hθ hθc i
  let K := ((2 : ℝ≥0∞) ^ (d + 2)) ^ (2⁻¹ : ℝ) *
    eLpNorm (fun x => classicalGradient θ x i) 2 volume
  have hK : K ≠ ⊤ := by
    have hJ : Continuous (fun x => classicalGradient θ x i) :=
      (continuous_apply i).comp (PDE.ContDiff.continuous_classicalGradient (hθ.of_le (by simp)))
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.pow_ne_top (by simp))) (hJ.memLp_of_hasCompactSupport
        (hθc.fderiv_apply (𝕜 := ℝ) (basisVec i))).eLpNorm_ne_top
  refine ⟨C + K, ENNReal.add_ne_top.mpr ⟨hC, hK⟩, ?_⟩
  intro a ha hai hweight f hf hfc
  have hlo : Ioc (0 : ℝ) (1 / 2) ⊆ Ioc 0 1 := Ioc_subset_Ioc le_rfl (by norm_num)
  have hhi : Ioc (1 / 2 : ℝ) 1 ⊆ Ioc 0 1 := Ioc_subset_Ioc_left (by norm_num)
  have hclo := contDiff_affineAverage_of_le_half ha (hai.mono_set hlo) measurableSet_Ioc
    Subset.rfl hf hfc hθ.continuous.measurable
      (hθ.continuous.integrable_of_hasCompactSupport hθc : Integrable θ volume)
  have hchi := contDiff_affineAverage_of_half_le ha (hai.mono_set hhi) measurableSet_Ioc
    (fun _ hs => hs.1.le) hf.continuous.measurable
    (hf.continuous.integrable_of_hasCompactSupport hfc : Integrable f volume) hθ hθc
  have hL (x : Vec d) : classicalGradient (affineAverage (Ioc 0 1) a f θ) x i =
      classicalGradient (affineAverage (Ioc 0 (1 / 2)) a f θ) x i +
      classicalGradient (affineAverage (Ioc (1 / 2) 1) a f θ) x i := by
    rw [affineAverage_eq_add_halves ha hai hf hfc hθ hθc, classicalGradient_apply,
      fderiv_add (hclo.differentiable (by simp) x) (hchi.differentiable (by simp) x)]
    rfl
  have hQ₁ := hbound measurableSet_Ioc (T := Ioc 0 (1 / 2)) Subset.rfl ha
    (hai.mono_set hlo) (fun s hs => hweight s (hlo hs)) hf hfc
  have hQ₂ := eLpNorm_classicalGradient_affineAverage_secondHalf_le measurableSet_Ioc
    (T := Ioc (1 / 2) 1) Subset.rfl ha (hai.mono_set hhi) (fun s hs => hweight s (hhi hs))
    hf hfc hθ hθc i
  simp_rw [hL]
  refine (eLpNorm_add_le (μ := volume) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  refine (add_le_add hQ₁ hQ₂).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_left (le_self_add : C ≤ C + K) _)
    (mul_le_mul_left (le_add_self : K ≤ C + K) _)

end IsotropicDrift.Foundations.Bogovskii
