/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.DerivativeKernelBounds
public import IsotropicDrift.Foundations.Bogovskii.CurrentKernel
public import IsotropicDrift.Foundations.Bogovskii.SmoothAffineAverage

/-!
# Integral formula for the time-truncated derivative

A positive lower time cutoff makes both iterated integrals absolutely
convergent for an integrable source. This gives a direct integral
operator to which the size and difference bounds apply uniformly.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The time weight carried to the ray coordinate after a lower cutoff. -/
@[expose] noncomputable def truncatedRayWeight (ε : ℝ) (a : ℝ → ℝ) (v : ℝ) : ℝ :=
  (Ioc ε 1).indicator a ((1 + v)⁻¹)

/-- The ray weight of the derivative of a lower-time truncation is
measurable and inherits the original bound. -/
theorem measurable_truncatedRayWeight {a : ℝ → ℝ} (ha : Measurable a) (ε : ℝ) :
    Measurable (truncatedRayWeight ε a) :=
  (ha.indicator measurableSet_Ioc).comp ((measurable_const.add measurable_id).inv)

/-- A pointwise bound for the weight with a cutoff between zero and one. -/
theorem abs_truncatedRayWeight_le_one {a : ℝ → ℝ}
    (ha : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) (v : ℝ) :
    |truncatedRayWeight ε a v| ≤ 1 := by
  unfold truncatedRayWeight
  by_cases hv : (1 + v)⁻¹ ∈ Ioc ε 1
  · rw [indicator_of_mem hv]
    exact ha _ ⟨hε.trans_lt hv.1, hv.2⟩
  · rw [indicator_of_notMem hv, abs_zero]
    exact zero_le_one

private theorem integral_truncated_derivative_density {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) (a : ℝ → ℝ) (f g : Vec d → ℝ) (x z : Vec d) :
    (∫ s in Ioc ε 1, a s * s⁻¹ * affineDensity f g s x z) =
      f z * scalarRayIntegral (d - 1) (truncatedRayWeight ε a) g x z := by
  let J (s : ℝ) := a s * s⁻¹ * affineDensity f g s x z
  have he : EqOn ((Ioc ε 1).indicator J)
      (fun s => (Ioc ε 1).indicator a s * s⁻¹ * affineDensity f g s x z) (Ioc 0 1) := by
    intro s _
    dsimp only
    by_cases hs : s ∈ Ioc ε 1
    · rw [indicator_of_mem hs, indicator_of_mem hs]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_mul, zero_mul]
  change (∫ s in Ioc ε 1, J s) = _
  have hI := setIntegral_indicator (s := Ioc (0 : ℝ) 1) (f := J) (μ := volume)
    (measurableSet_Ioc (a := ε) (b := 1))
  rw [inter_eq_right.mpr (Ioc_subset_Ioc_left hε.le)] at hI
  rw [← hI]
  rw [setIntegral_congr_fun measurableSet_Ioc he, integral_Ioc_eq_reciprocal_ray]
  unfold scalarRayIntegral
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only [J, affineDensity, truncatedRayWeight]
  rw [abs_neg, abs_of_nonneg (by positivity), inv_inv, inv_pow, inv_inv]
  have hy : z + (1 + v) • (x - z) = x + v • (x - z) := by
    rw [add_smul, one_smul]
    abel
  have hpow : (1 + v) ^ d = (1 + v) ^ (d - 1) * (1 + v) := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  rw [hy, hpow]
  have hv₀ : 1 + v ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one hv.le).ne'
  field_simp

/-- The classical derivative of the time-truncated affine average is
the integral against the scalar ray kernel of order minus the dimension. -/
theorem classicalGradient_affineAverage_truncated_eq_ray {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) {a : ℝ → ℝ} (ha : Measurable a)
    (hai : IntegrableOn a (Ioc ε 1)) {f θ : Vec d → ℝ} (hf : Measurable f)
    (hfi : Integrable f) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (x : Vec d) (i : Fin d) :
    classicalGradient (affineAverage (Ioc ε 1) a f θ) x i =
      ∫ z, f z * scalarRayIntegral (d - 1) (truncatedRayWeight ε a)
        (fun y => classicalGradient θ y i) x z := by
  rw [classicalGradient_affineAverage_of_pos_le ha hai measurableSet_Ioc hε
    (fun _ hs => hs.1.le) hf hfi hθ hθc]
  let g : Vec d → ℝ := fun y => classicalGradient θ y i
  have hgc : Continuous g := (continuous_apply i).comp
    (PDE.ContDiff.continuous_classicalGradient (hθ.of_le (by simp)))
  have hg : HasCompactSupport g := hθc.fderiv_apply (𝕜 := ℝ) (basisVec i)
  obtain ⟨B, hB⟩ := hgc.bounded_above_of_compact_support hg
  let W (s : ℝ) := a s * s⁻¹ * (s ^ d)⁻¹
  have hW : IntegrableOn W (Ioc ε 1) := by
    have hm : AEStronglyMeasurable (fun s : ℝ => s⁻¹ * (s ^ d)⁻¹)
        (volume.restrict (Ioc ε 1)) := by fun_prop
    have he : W = fun s => a s * (s⁻¹ * (s ^ d)⁻¹) := by
      funext s
      exact mul_assoc _ _ _
    rw [he]
    refine hai.mul_bdd hm (c := ε⁻¹ * (ε⁻¹) ^ d) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs₀ := hε.trans hs.1
    have hsinv := inv_anti₀ hε hs.1.le
    rw [← inv_pow, norm_mul, norm_pow, Real.norm_of_nonneg (inv_nonneg.mpr hs₀.le)]
    exact mul_le_mul hsinv (pow_le_pow_left₀ (inv_nonneg.mpr hs₀.le) hsinv d) (by positivity)
      (by positivity)
  have hWf := hW.mul_prod hfi
  have hInt : Integrable (fun q : ℝ × Vec d => a q.1 * q.1⁻¹ * affineDensity f g q.1 x q.2)
      ((volume.restrict (Ioc ε 1)).prod volume) := by
    have hgmeas : Measurable (fun q : ℝ × Vec d => g (q.2 + q.1⁻¹ • (x - q.2))) := by fun_prop
    have hint := hWf.mul_bdd hgmeas.aestronglyMeasurable (ae_of_all _ fun q => hB _)
    simpa only [W, affineDensity, mul_assoc] using hint
  change (∫ s in Ioc ε 1, a s * s⁻¹ * ∫ z, affineDensity f g s x z) = _
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun s z => a s * s⁻¹ * affineDensity f g s x z) hInt]
  apply integral_congr_ae
  exact ae_of_all _ fun z => integral_truncated_derivative_density hd hε a f g x z

end IsotropicDrift.Foundations.Bogovskii
