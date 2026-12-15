/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayInterpolation
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# Absolute integrability of the supported homotopy pairings

The inverse spatial dilation cancels the apparent pole at interpolation
time one. This gives Fubini for (e.homotopy), including for
measurable integrable currents.
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Foundations.DeRham

open PDE

private noncomputable abbrev timeVolume := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)

private noncomputable def kernelPair {d : ℕ} (w : ℝ → ℝ)
    (θ f q : Vec d → ℝ) (i : Fin d) (x z : Vec d) (s : ℝ) : ℝ :=
  (w s * ((1 - s) ^ (d + 1))⁻¹) * θ (interpolationCentre x z s) * (x i - z i) * f z * q x

/-- The coordinate pairing after changing observation to centre, with
a time weight common to the supported operators in both degrees. -/
@[expose] noncomputable def weightedInwardPair {d : ℕ} (w : ℝ → ℝ) (θ f q : Vec d → ℝ)
    (i : Fin d) (z y : Vec d) (s : ℝ) : ℝ :=
  w s * θ y * (y i - z i) * f z * q (dilationRay y z s)

/-- The skew operator uses the weight (s) in the inward coordinate. -/
@[expose] noncomputable def inwardPair {d : ℕ} (θ f q : Vec d → ℝ) (i : Fin d)
    (z y : Vec d) (s : ℝ) : ℝ :=
  weightedInwardPair id θ f q i z y s

private theorem measurable_kernelPair {d : ℕ} {w : ℝ → ℝ} {θ f q : Vec d → ℝ}
    (hw : Measurable w) (hθ : Measurable θ) (hf : Measurable f) (hq : Measurable q) (i : Fin d) :
    Measurable (fun p : (Vec d × ℝ) × Vec d => kernelPair w θ f q i p.2 p.1.1 p.1.2) := by
  unfold kernelPair interpolationCentre dilationRay
  fun_prop

private theorem measurable_weightedInwardPair {d : ℕ} {w : ℝ → ℝ} {θ f q : Vec d → ℝ}
    (hw : Measurable w) (hθ : Measurable θ) (hf : Measurable f) (hq : Measurable q) (i : Fin d) :
    Measurable (fun p : (Vec d × ℝ) × Vec d => weightedInwardPair w θ f q i p.1.1 p.2 p.1.2) := by
  unfold weightedInwardPair dilationRay
  fun_prop

private theorem kernelPair_factor {d : ℕ} {w : ℝ → ℝ} (θ f q : Vec d → ℝ) (i : Fin d)
    (x z : Vec d) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    kernelPair w θ f q i x z s =
      ((1 - s) ^ d)⁻¹ * weightedInwardPair w θ f q i z (interpolationCentre x z s) s := by
  have h : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hc := congrArg (fun w : Vec d => w i) (dilationRay_sub_source
    (interpolationCentre x z s) z s)
  rw [dilationRay_interpolationCentre x z hs.2] at hc
  change x i - z i = (1 - s) * (interpolationCentre x z s i - z i) at hc
  rw [kernelPair, weightedInwardPair, hc, dilationRay_interpolationCentre x z hs.2,
    pow_succ, mul_inv]
  field_simp

private theorem integral_kernelPair_at {d : ℕ} {w : ℝ → ℝ} (θ f q : Vec d → ℝ) (i : Fin d)
    (z : Vec d) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∫ x, kernelPair w θ f q i x z s) = ∫ y, weightedInwardPair w θ f q i z y s := by
  simp_rw [kernelPair_factor (w := w) θ f q i _ z hs]
  rw [integral_const_mul, integral_comp_interpolationCentre (fun y => weightedInwardPair w θ f q i z y s) z hs.2, ← mul_assoc,
    inv_mul_cancel₀ (pow_pos (sub_pos.mpr hs.2) _).ne', one_mul]

private theorem integral_norm_kernelPair_at {d : ℕ} {w : ℝ → ℝ} (θ f q : Vec d → ℝ) (i : Fin d)
    (z : Vec d) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∫ x, ‖kernelPair w θ f q i x z s‖) = ∫ y, ‖weightedInwardPair w θ f q i z y s‖ := by
  have h : 0 < (1 - s) ^ d := pow_pos (sub_pos.mpr hs.2) _
  simp_rw [kernelPair_factor (w := w) θ f q i _ z hs, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
  rw [integral_const_mul, integral_comp_interpolationCentre (fun y => ‖weightedInwardPair w θ f q i z y s‖) z hs.2, ← mul_assoc,
    inv_mul_cancel₀ h.ne', one_mul]

private theorem integrable_kernelPair_at {d : ℕ} {w : ℝ → ℝ} {θ f q : Vec d → ℝ} (i : Fin d)
    (z : Vec d) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hg : Integrable (fun y => weightedInwardPair w θ f q i z y s)) :
    Integrable (fun x => kernelPair w θ f q i x z s) := by
  let g : Vec d → ℝ := fun y => weightedInwardPair w θ f q i z y s
  have h : (1 - s)⁻¹ ≠ 0 := (inv_pos.mpr (sub_pos.mpr hs.2)).ne'
  have h₁ : Integrable (fun y => g (z + y)) :=
    hg.comp_add_left z
  have h₂ : Integrable (fun y : Vec d => g (z + (1 - s)⁻¹ • y)) :=
    (integrable_comp_smul_iff volume (fun y => g (z + y)) h).2 h₁
  have h₃ : Integrable (fun x => g (interpolationCentre x z s)) := h₂.comp_sub_right z
  simpa only [kernelPair_factor (w := w) θ f q i _ z hs] using h₃.const_mul (((1 - s) ^ d)⁻¹)

/-- The inward ray pairing is integrable for a bounded time weight. -/
theorem integrable_weightedInwardPair {d : ℕ} {w : ℝ → ℝ}
    (hw : Measurable w) (hwB : ∀ s ∈ Ioo (0 : ℝ) 1, ‖w s‖ ≤ 1) {θ f q : Vec d → ℝ}
    (hθ : Integrable θ) (hf : Integrable f) (hθm : Measurable θ) (hfm : Measurable f)
    (hqm : Measurable q) (hθc : HasCompactSupport θ) (hfc : HasCompactSupport f)
    {B : ℝ} (_hB : 0 ≤ B) (hq : ∀ x, ‖q x‖ ≤ B) (i : Fin d) :
    Integrable (fun p : (Vec d × ℝ) × Vec d => weightedInwardPair w θ f q i p.1.1 p.2 p.1.2)
      ((volume.prod (volume.restrict (Ioo (0 : ℝ) 1))).prod volume) := by
  obtain ⟨D, hD⟩ := (hfc.prod hθc).exists_bound_of_continuousOn
    (f := fun p : Vec d × Vec d => p.2 i - p.1 i) (by fun_prop)
  have ht : Integrable (fun _ : ℝ => (1 : ℝ)) timeVolume :=
    integrable_const 1
  have hdom : Integrable (fun p : (Vec d × ℝ) × Vec d =>
      (max D 0 * B) * ((‖f p.1.1‖ * 1) * ‖θ p.2‖)) ((volume.prod timeVolume).prod volume) :=
    ((hf.norm.mul_prod ht).mul_prod hθ.norm).const_mul _
  apply hdom.mono' (measurable_weightedInwardPair hw hθm hfm hqm i).aestronglyMeasurable
  have hae : ∀ᵐ p : (Vec d × ℝ) × Vec d ∂((volume.prod timeVolume).prod volume),
      p.1.2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage
      (measurable_snd.comp measurable_fst))).2
      ((Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).2
        (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioo) |>.mono fun _ h => ae_of_all _ fun _ => h)
  filter_upwards [hae] with p hp
  by_cases hz : p.1.1 ∈ tsupport f
  · by_cases hy : p.2 ∈ tsupport θ
    · have hs : ‖w p.1.2‖ ≤ 1 := hwB p.1.2 hp
      have hdist := (hD (p.1.1, p.2) ⟨hz, hy⟩).trans (le_max_left D 0)
      simp only [weightedInwardPair, norm_mul]
      calc
        _ ≤ 1 * ‖θ p.2‖ * max D 0 * ‖f p.1.1‖ * B := by gcongr; exact hq _
        _ = _ := by ring
    · simp only [weightedInwardPair, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul,
        norm_zero]
      positivity
  · simp only [weightedInwardPair, image_eq_zero_of_notMem_tsupport hz, mul_zero, zero_mul,
      norm_zero]
    positivity

private theorem integrable_kernelPair {d : ℕ} {w : ℝ → ℝ} {θ f q : Vec d → ℝ} {i : Fin d}
    (hw : Measurable w) (hθ : Measurable θ) (hf : Measurable f) (hq : Measurable q)
    (hG : Integrable (fun p : (Vec d × ℝ) × Vec d => weightedInwardPair w θ f q i p.1.1 p.2 p.1.2)
      ((volume.prod timeVolume).prod volume)) :
    Integrable (fun p : (Vec d × ℝ) × Vec d => kernelPair w θ f q i p.2 p.1.1 p.1.2)
      ((volume.prod (volume.restrict (Ioo (0 : ℝ) 1))).prod volume) := by
  have hae : ∀ᵐ p : Vec d × ℝ ∂(volume.prod timeVolume), p.2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).2
      (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioo)
  apply (integrable_prod_iff (measurable_kernelPair hw hθ hf hq i).aestronglyMeasurable).2
  constructor
  · filter_upwards [hae, hG.prod_right_ae] with p hp hGp
    exact integrable_kernelPair_at (w := w) i p.1 hp hGp
  · exact hG.integral_norm_prod_left.congr (hae.mono fun p hp =>
      (integral_norm_kernelPair_at (w := w) θ f q i p.1 hp).symm)

/-- Rotate three integrations when the full integrand is absolutely integrable. -/
theorem integral_triple_rotate {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} {τ : Measure C} [SFinite μ] [SFinite ν] [SFinite τ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : A → B → C → E}
    (h : Integrable (fun p : (A × B) × C => F p.1.1 p.1.2 p.2) ((μ.prod ν).prod τ)) :
    (∫ c, ∫ a, ∫ b, F a b c ∂ν ∂μ ∂τ) = ∫ a, ∫ b, ∫ c, F a b c ∂τ ∂ν ∂μ := by
  have hswap : Integrable (fun p : C × (A × B) => F p.2.1 p.2.2 p.1)
      (τ.prod (μ.prod ν)) := h.swap
  calc
    _ = ∫ c, ∫ p : A × B, F p.1 p.2 c ∂(μ.prod ν) ∂τ := by
      apply integral_congr_ae
      filter_upwards [hswap.prod_right_ae] with c hc
      exact (integral_prod _ hc).symm
    _ = ∫ p : A × B, ∫ c, F p.1 p.2 c ∂τ ∂(μ.prod ν) := integral_integral_swap hswap
    _ = _ := integral_prod _ h.integral_prod_left

private theorem norm_id_le_one_on_unitInterval :
    ∀ s ∈ Ioo (0 : ℝ) 1, ‖id s‖ ≤ 1 := fun _ hs =>
  (Real.norm_of_nonneg hs.1.le).trans_le hs.2.le

/-- Absolute integrability of the inward pairing, ordered by centre, time,
and source. This is the pairing used against the solenoidal current. -/
theorem integrable_inwardPair_centre_time_source {d : ℕ} {θ f q : Vec d → ℝ}
    (hθ : Integrable θ) (hf : Integrable f) (hθm : Measurable θ) (hfm : Measurable f)
    (hqm : Measurable q) (hθc : HasCompactSupport θ) (hfc : HasCompactSupport f)
    {B : ℝ} (hB : 0 ≤ B) (hq : ∀ x, ‖q x‖ ≤ B) (i : Fin d) :
    Integrable (fun p : Vec d × (ℝ × Vec d) => inwardPair θ f q i p.2.2 p.1 p.2.1)
      (volume.prod ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume)) := by
  have h := integrable_weightedInwardPair measurable_id norm_id_le_one_on_unitInterval
    hθ hf hθm hfm hqm hθc hfc hB hq i
  have h₅ : Integrable (fun p : Vec d × (Vec d × ℝ) =>
      inwardPair θ f q i p.2.1 p.1 p.2.2) (volume.prod (volume.prod timeVolume)) := h.swap
  apply (integrable_prod_iff ?_).2
  · refine ⟨h₅.prod_right_ae.mono (fun y hy => hy.swap), ?_⟩
    refine h₅.integral_norm_prod_left.congr (ae_of_all _ fun y => ?_)
    exact (integral_prod_swap (fun p : Vec d × ℝ => ‖inwardPair θ f q i p.1 y p.2‖)).symm
  · unfold inwardPair weightedInwardPair dilationRay
    exact Measurable.aestronglyMeasurable (by fun_prop)

private theorem integral_kernelPair_time {d : ℕ} {w : ℝ → ℝ}
    (θ f q : Vec d → ℝ) (i : Fin d) (x z : Vec d) :
    (∫ s in Ioo (0 : ℝ) 1, kernelPair w θ f q i x z s) =
      (∫ s in Ioo (0 : ℝ) 1, (w s * ((1 - s) ^ (d + 1))⁻¹) * θ (interpolationCentre x z s)) *
        (x i - z i) * f z * q x := by
  simp only [kernelPair, integral_mul_const]

/-- A scalar kernel in interpolation coordinates pairs by integration
against the corresponding inward-ray weight. -/
theorem integrable_kernel_pair_and_integral_eq {d : ℕ} {w : ℝ → ℝ}
    (hw : Measurable w) (hwB : ∀ s ∈ Ioo (0 : ℝ) 1, ‖w s‖ ≤ 1)
    {θ f q : Vec d → ℝ} (hθ : Integrable θ) (hf : Integrable f)
    (hθm : Measurable θ) (hfm : Measurable f) (hqm : Measurable q)
    (hθc : HasCompactSupport θ) (hfc : HasCompactSupport f)
    {B : ℝ} (hB : 0 ≤ B) (hq : ∀ x, ‖q x‖ ≤ B) (i : Fin d)
    {K : Vec d → Vec d → ℝ}
    (hK : ∀ x z, K x z = (∫ s in Ioo (0 : ℝ) 1,
      (w s * ((1 - s) ^ (d + 1))⁻¹) * θ (interpolationCentre x z s)) * (x i - z i)) :
    (∀ᵐ x : Vec d ∂volume, Integrable (fun z => K x z * f z * q x)) ∧
      Integrable (fun x => (∫ z, K x z * f z) * q x) ∧
      (∫ x, (∫ z, K x z * f z) * q x) =
        ∫ z, ∫ s in Ioo (0 : ℝ) 1, ∫ y, weightedInwardPair w θ f q i z y s := by
  have hG := integrable_weightedInwardPair hw hwB hθ hf hθm hfm hqm hθc hfc hB hq i
  have hF := integrable_kernelPair hw hθm hfm hqm hG
  have hswap : Integrable (fun p : Vec d × (Vec d × ℝ) =>
      kernelPair w θ f q i p.1 p.2.1 p.2.2) (volume.prod (volume.prod timeVolume)) := hF.swap
  have ht (x z : Vec d) :
      (∫ s in Ioo (0 : ℝ) 1, kernelPair w θ f q i x z s) = K x z * f z * q x := by
    rw [integral_kernelPair_time, hK]
  have hfub : (fun x => ∫ p : Vec d × ℝ, kernelPair w θ f q i x p.1 p.2
      ∂(volume.prod timeVolume)) =ᵐ[volume]
      (fun x => (∫ z, K x z * f z) * q x) := by
    filter_upwards [hswap.prod_right_ae] with x hx
    rw [integral_prod _ hx, ← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ (ht x)
  refine ⟨hswap.prod_right_ae.mono (fun x hx => hx.integral_prod_left.congr
    (ae_of_all _ (ht x))), hswap.integral_prod_left.congr hfub, ?_⟩
  simp_rw [← integral_mul_const, ← ht]
  calc
    _ = ∫ z, ∫ s in Ioo (0 : ℝ) 1, ∫ x, kernelPair w θ f q i x z s := integral_triple_rotate hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs => integral_kernelPair_at (w := w) θ f q i z hs

/-- The coordinate operator paired against a bounded test is integrable,
and its integral equals the inward pairing ordered by centre, time, source. -/
theorem integrable_rayKernel_pair_and_integral_eq {d : ℕ} (hd : 2 ≤ d)
    {θ f q : Vec d → ℝ}
    (hθ : Integrable θ) (hf : Integrable f) (hθm : Measurable θ) (hfm : Measurable f)
    (hqm : Measurable q) (hθc : HasCompactSupport θ) (hfc : HasCompactSupport f)
    {B : ℝ} (hB : 0 ≤ B) (hq : ∀ x, ‖q x‖ ≤ B) (i : Fin d) :
    (∀ᵐ x : Vec d ∂volume, Integrable (fun z => rayKernel θ x z i * f z * q x)) ∧
      Integrable (fun x => (∫ z, rayKernel θ x z i * f z) * q x) ∧
      (∫ x, (∫ z, rayKernel θ x z i * f z) * q x) =
        ∫ y, ∫ s in Ioo (0 : ℝ) 1, ∫ z, inwardPair θ f q i z y s := by
  have hK (x z : Vec d) : rayKernel θ x z i = (∫ s in Ioo (0 : ℝ) 1,
      (id s * ((1 - s) ^ (d + 1))⁻¹) * θ (interpolationCentre x z s)) * (x i - z i) := by
    simp only [rayKernel, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, rayWeight_eq_integral_interpolation hd,
      interpolationWeight, id_eq]
  obtain ⟨h₁, h₂, h₃⟩ := integrable_kernel_pair_and_integral_eq measurable_id norm_id_le_one_on_unitInterval
    hθ hf hθm hfm hqm hθc hfc hB hq i hK
  refine ⟨h₁, h₂, h₃.trans ?_⟩
  have hG := integrable_weightedInwardPair measurable_id norm_id_le_one_on_unitInterval
    hθ hf hθm hfm hqm hθc hfc hB hq i
  calc
    _ = ∫ y, ∫ z, ∫ s in Ioo (0 : ℝ) 1, inwardPair θ f q i z y s := (integral_triple_rotate hG).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hG.prod_left_ae] with y hy
      exact integral_integral_swap hy

end IsotropicDrift.Foundations.DeRham
