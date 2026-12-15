/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.TruncatedDerivative
public import IsotropicDrift.Foundations.DeRham.RegularRayKernel
public import IsotropicDrift.Foundations.DeRham.ScaleKernelOperator

/-!
# Singular and integrable parts of the finite ray derivative

The derivative of the finite ray splits into two fixed cancelled affine
profiles and two order-one remainder kernels. This is the decomposition
used for the uniform derivative bound.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The coordinate derivative of the averaging density. -/
@[expose] noncomputable def rayDensityDerivative {d : ℕ} (θ : Vec d → ℝ)
    (k : Fin d) (y : Vec d) : ℝ :=
  fderiv ℝ θ y (basisVec k)

/-- The remainder due to the base-point derivative, including the one
additional displacement factor. -/
@[expose] noncomputable def basePointRayKernel {d : ℕ} (θ : Vec d → ℝ) (V : ℝ)
    (i k : Fin d) (x z : Vec d) : ℝ :=
  (x i - z i) * truncatedProfileKernel V (fun v => v * (1 + v) ^ (d - 2))
    (fun _ y => rayDensityDerivative θ k y) x z

/-- The remainder due to the lower powers of ray time in the displacement term. -/
@[expose] noncomputable def lowerDisplacementRayKernel {d : ℕ} (θ : Vec d → ℝ) (V : ℝ)
    (i k : Fin d) (x z : Vec d) : ℝ :=
  truncatedProfileKernel V (lowerRayWeight d) (fun x y => displacementDerivativeProfile θ x y i k)
    x z

private theorem integrable_weighted_ray_section {d : ℕ} {K : Set (Vec d)} (hK : IsCompact K)
    {V : ℝ} {a : ℝ → ℝ} (ha : Measurable a) {A : ℝ} (hA : ∀ v ∈ Ioc 0 V, ‖a v‖ ≤ A)
    {b : ℝ × Vec d → ℝ} (hb : Continuous b) {f : Vec d → ℝ} (hf : Integrable f) :
    Integrable (fun p : ℝ × Vec d => a p.1 * b p * f p.2)
      ((volume.restrict (Ioc 0 V)).prod (volume.restrict K)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 V)
  let ν := (volume : Measure (Vec d)).restrict K
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hb.continuousOn
    (s := Icc (0 : ℝ) V ×ˢ K)
  have hdom := ((integrable_const (μ := μ) (1 : ℝ)).mul_prod
    (hf.integrableOn (s := K)).norm).const_mul (max A 0 * max B 0)
  have hm : AEStronglyMeasurable (fun p : ℝ × Vec d => a p.1 * b p * f p.2) (μ.prod ν) :=
    ((ha.comp measurable_fst).aestronglyMeasurable.mul hb.aestronglyMeasurable).mul
      (hf.integrableOn (s := K)).aestronglyMeasurable.comp_snd
  apply hdom.mono' hm
  have hae : ∀ᵐ p : ℝ × Vec d ∂(μ.prod ν), p ∈ Ioc (0 : ℝ) V ×ˢ K :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod hK.isClosed.measurableSet)).2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ha' =>
        (ae_restrict_mem hK.isClosed.measurableSet).mono fun _ hb' => ⟨ha', hb'⟩)
  filter_upwards [hae] with p hp
  simp only [norm_mul, one_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul ((hA _ hp.1).trans (le_max_left _ _)) ((hB p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩).trans
      (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)

private theorem bounded_on_Ioc_of_continuous {V : ℝ} {a : ℝ → ℝ} (ha : Continuous a) :
    ∃ A : ℝ, ∀ v ∈ Ioc 0 V, ‖a v‖ ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := V)).exists_bound_of_continuousOn ha.continuousOn
  exact ⟨A, fun _ hv => hA _ (Ioc_subset_Icc_self hv)⟩

private theorem bounded_on_Ioc_principal_weight {d : ℕ} {V : ℝ} :
    ∃ A : ℝ, ∀ v ∈ Ioc 0 V, ‖if 1 < v then v ^ (d - 1) else 0‖ ≤ A := by
  obtain ⟨A, hA⟩ := bounded_on_Ioc_of_continuous (V := V)
    (continuous_id.pow (d - 1))
  refine ⟨max A 0, fun v hv => ?_⟩
  by_cases h : 1 < v
  · simp only [h, ite_true]
    exact (hA v hv).trans (le_max_left _ _)
  · simp only [h, ite_false, norm_zero, le_max_right]

private theorem integral_ray_section_by_source {d : ℕ} {K : Set (Vec d)}
    {V : ℝ} {a : ℝ → ℝ} {b : ℝ × Vec d → ℝ} {f : Vec d → ℝ}
    (hf0 : ∀ z ∉ K, f z = 0)
    (hi : Integrable (fun p : ℝ × Vec d => a p.1 * b p * f p.2)
      ((volume.restrict (Ioc 0 V)).prod (volume.restrict K))) :
    (∫ p : ℝ × Vec d, a p.1 * b p * f p.2
      ∂((volume.restrict (Ioc 0 V)).prod (volume.restrict K))) =
      ∫ z, (∫ v in Ioc 0 V, a v * b (v, z)) * f z := by
  rw [integral_prod_symm _ hi]
  simp only [integral_mul_const]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [hf0 z hz, mul_zero]

private theorem integral_ray_section_by_time {d : ℕ} {K : Set (Vec d)}
    {V : ℝ} {a : ℝ → ℝ} {b : ℝ × Vec d → ℝ} {f : Vec d → ℝ}
    (hf0 : ∀ z ∉ K, f z = 0)
    (hi : Integrable (fun p : ℝ × Vec d => a p.1 * b p * f p.2)
      ((volume.restrict (Ioc 0 V)).prod (volume.restrict K))) :
    (∫ p : ℝ × Vec d, a p.1 * b p * f p.2
      ∂((volume.restrict (Ioc 0 V)).prod (volume.restrict K))) =
      ∫ v in Ioc 0 V, a v * ∫ z, b (v, z) * f z := by
  rw [integral_prod _ hi]
  simp only [mul_assoc, integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [hf0 z hz, mul_zero]

/-- The displacement-derivative profile is jointly continuous for a C¹ density. -/
theorem continuous_displacementDerivativeProfile {d : ℕ} {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ 1 θ) (i k : Fin d) :
    Continuous (fun p : Vec d × Vec d => displacementDerivativeProfile θ p.1 p.2 i k) := by
  have hD : Continuous (rayDensityDerivative θ k) :=
    (hθ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  change Continuous (fun p : Vec d × Vec d =>
    (if i = k then 1 else 0) * θ p.2 + (p.2 i - p.1 i) * rayDensityDerivative θ k p.2)
  have hθc := hθ.continuous
  fun_prop

/-- The derivative of the finite scalar ray is a sum of two integrable
remainders and the two fixed-profile cancelled operators. -/
theorem fderiv_truncatedRayComponent_split {d : ℕ} (hd : 2 ≤ d)
    {θ f : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hfm : Measurable f) (hfI : Integrable f) {K : Set (Vec d)} (hK : IsCompact K) (hf0 : ∀ z ∉ K, f z = 0)
    {V : ℝ} (hV : 1 ≤ V) (i k : Fin d) (x : Vec d) :
    fderiv ℝ (truncatedRayComponent θ f K V i) x (basisVec k) =
      (∫ z, lowerDisplacementRayKernel θ V i k x z * f z) +
      (∫ z, basePointRayKernel θ V i k x z * f z) +
      ((∫ z, affineScaleKernel V⁻¹ (fun y => displacementDerivativeProfile θ 0 y i k) x z * f z) -
        x i * ∫ z, affineScaleKernel V⁻¹ (rayDensityDerivative θ k) x z * f z) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 V)
  let ν := (volume : Measure (Vec d)).restrict K
  let a : ℝ → ℝ := fun v => v * (1 + v) ^ (d - 2)
  let a₀ : ℝ → ℝ := fun v => if 1 < v then v ^ (d - 1) else 0
  let P : ℝ × Vec d → Vec d := fun p => x + p.1 • (x - p.2)
  let b₁ : ℝ × Vec d → ℝ := fun p => displacementDerivativeProfile θ x (P p) i k
  let b₂ : ℝ × Vec d → ℝ := fun p => (x i - p.2 i) * rayDensityDerivative θ k (P p)
  let k₁ := fun y => displacementDerivativeProfile θ 0 y i k
  let k₂ := rayDensityDerivative θ k
  have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  have ha : Continuous a := by dsimp only [a]; fun_prop
  have ha₀ : Measurable a₀ := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.pow_const _) measurable_const
  have hP : Continuous P := by dsimp only [P]; fun_prop
  have hk₂ : Continuous k₂ := (hθ₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hb₁ : Continuous b₁ :=
    (continuous_displacementDerivativeProfile hθ₁ i k).comp (continuous_const.prodMk hP)
  have hb₂ : Continuous b₂ := by
    change Continuous (fun p : ℝ × Vec d => (x i - p.2 i) * k₂ (P p))
    fun_prop
  have hk₁ : Continuous k₁ :=
    (continuous_displacementDerivativeProfile hθ₁ i k).comp (continuous_const.prodMk continuous_id)
  obtain ⟨A, hA⟩ := bounded_on_Ioc_of_continuous (V := V) ha
  obtain ⟨A₀, hA₀⟩ := bounded_on_Ioc_principal_weight (d := d) (V := V)
  have hi (b : ℝ × Vec d → ℝ) (hb : Continuous b) :
      Integrable (fun p => a p.1 * b p * f p.2) (μ.prod ν) :=
    integrable_weighted_ray_section hK ha.measurable hA hb hfI
  have hi₀ (b : ℝ × Vec d → ℝ) (hb : Continuous b) :
      Integrable (fun p => a₀ p.1 * b p * f p.2) (μ.prod ν) :=
    integrable_weighted_ray_section hK ha₀ hA₀ hb hfI
  have hi₁ : Integrable (fun p => lowerRayWeight d p.1 * b₁ p * f p.2) (μ.prod ν) := by
    have h := (hi b₁ hb₁).sub (hi₀ b₁ hb₁)
    change Integrable (fun p => a p.1 * b₁ p * f p.2 - a₀ p.1 * b₁ p * f p.2) (μ.prod ν) at h
    convert h using 1
    funext p
    dsimp only [lowerRayWeight, a, a₀]
    ring
  have hI₂ : (∫ p : ℝ × Vec d, a p.1 * b₂ p * f p.2 ∂(μ.prod ν)) =
      ∫ z, basePointRayKernel θ V i k x z * f z := by
    rw [integral_ray_section_by_source hf0 (hi b₂ hb₂)]
    simp only [basePointRayKernel, truncatedProfileKernel, a, b₂, P, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun v => by ring
  have hlead (b : Vec d → ℝ) (hb : Continuous b) (hbc : HasCompactSupport b) :
      (∫ p : ℝ × Vec d, a₀ p.1 * b (P p) * f p.2 ∂(μ.prod ν)) =
        ∫ z, affineScaleKernel V⁻¹ b x z * f z := by
    have hh := integral_ray_section_by_time (b := fun p => b (P p)) hf0 (hi₀ _ (hb.comp hP))
    rw [hh]
    have he : (∫ v in Ioc 0 V, a₀ v * ∫ z, b (x + v • (x - z)) * f z) =
        ∫ v in Ioc 1 V, v ^ (d - 1) * ∫ z, b (x + v • (x - z)) * f z := by
      let g : ℝ → ℝ := fun v => v ^ (d - 1) * ∫ z, b (x + v • (x - z)) * f z
      have hpoint : (fun v => a₀ v * ∫ z, b (x + v • (x - z)) * f z) =
          (Ioi (1 : ℝ)).indicator g := by
        funext v
        by_cases hv : 1 < v
        · rw [indicator_of_mem (show v ∈ Ioi (1 : ℝ) from hv)]
          simp only [a₀, hv, ite_true, g]
        · rw [indicator_of_notMem (show v ∉ Ioi (1 : ℝ) from hv)]
          simp only [a₀, hv, ite_false, zero_mul]
      rw [hpoint, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have hi' : Ioi (1 : ℝ) ∩ Ioc 0 V = Ioc 1 V := by
        ext v
        exact ⟨fun hv => ⟨hv.1, hv.2.2⟩, fun hv => ⟨hv.1, zero_lt_one.trans hv.1, hv.2⟩⟩
      rw [hi']
    rw [he, integral_principal_ray_eq_scale (by omega) b f x hV]
    obtain ⟨M, hM⟩ := hb.bounded_above_of_compact_support hbc
    exact (integral_affineScaleKernel_mul_eq (inv_pos.mpr (zero_lt_one.trans_le hV)) hb.measurable
      hfm ((norm_nonneg _).trans (hM 0))
      (fun y => by simpa only [Real.norm_eq_abs] using hM y) hfI x).symm
  have hk₂c : HasCompactSupport k₂ := hθc.fderiv_apply ℝ (basisVec k)
  have hk₁c : HasCompactSupport k₁ := by
    have he : k₁ = fun y => fderiv ℝ (fun w => (w i - (0 : Vec d) i) * θ w) y (basisVec k) := by
      funext y
      exact displacementDerivativeProfile_eq_fderiv (hθ₁.differentiable one_ne_zero) 0 y i k
    rw [he]
    exact hθc.mul_left.fderiv_apply ℝ (basisVec k)
  have hS : (∫ p : ℝ × Vec d, a₀ p.1 * b₁ p * f p.2 ∂(μ.prod ν)) =
      (∫ z, affineScaleKernel V⁻¹ k₁ x z * f z) -
        x i * ∫ z, affineScaleKernel V⁻¹ k₂ x z * f z := by
    have he (p : ℝ × Vec d) : a₀ p.1 * b₁ p * f p.2 =
        a₀ p.1 * k₁ (P p) * f p.2 - x i * (a₀ p.1 * k₂ (P p) * f p.2) := by
      simp only [b₁, displacementDerivativeProfile_eq_sub_fixed θ x, k₁, k₂, rayDensityDerivative]
      ring
    simp_rw [he]
    have hleft : Integrable (fun p : ℝ × Vec d => a₀ p.1 * k₁ (P p) * f p.2) (μ.prod ν) :=
      hi₀ _ (hk₁.comp hP)
    have hright : Integrable (fun p : ℝ × Vec d => a₀ p.1 * k₂ (P p) * f p.2) (μ.prod ν) :=
      hi₀ _ (hk₂.comp hP)
    rw [integral_sub hleft (hright.const_mul _),
      integral_const_mul, hlead k₁ hk₁ hk₁c, hlead k₂ hk₂ hk₂c]
  rw [fderiv_truncatedRayComponent_eq hθ₁ hfI hK i k x]
  have he (p : ℝ × Vec d) : a p.1 * (b₁ p + b₂ p) * f p.2 =
      (lowerRayWeight d p.1 * b₁ p * f p.2 + a p.1 * b₂ p * f p.2) +
        a₀ p.1 * b₁ p * f p.2 := by
    dsimp only [a, a₀, lowerRayWeight]
    ring
  change (∫ p : ℝ × Vec d, a p.1 * (b₁ p + b₂ p) * f p.2 ∂(μ.prod ν)) = _
  simp_rw [he]
  have hh := integral_add (hi₁.add (hi b₂ hb₂)) (hi₀ b₁ hb₁)
  simp only [Pi.add_apply] at hh
  rw [hh, integral_add hi₁ (hi b₂ hb₂),
    hI₂, hS, integral_ray_section_by_source hf0 hi₁]
  rfl

end IsotropicDrift.Foundations.DeRham
