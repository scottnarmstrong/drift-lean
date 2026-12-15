/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineAverageSymmetry
public import IsotropicDrift.Foundations.Bogovskii.SmoothAffineIntegral

/-!
# Smooth data for both halves of the affine path

For Section 2 of an earlier version and Section 4 of an earlier version. Each half can be written
as a smooth integral by placing its bounded dilation on the smooth
endpoint density.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem contDiff_and_integrable_affineDensity {d : ℕ} {T : Set ℝ}
    {a u : ℝ → ℝ} (ha : Measurable a) (hai : IntegrableOn a T) (hu : Measurable u)
    (hT : MeasurableSet T) {ε : ℝ} (hε : 0 < ε) (hu₂ : ∀ s ∈ T, ε ≤ u s)
    {f θ : Vec d → ℝ} (hfm : Measurable f) (hfi : Integrable f)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ s in T, a s * ∫ z, affineDensity f θ (u s) x z) ∧
      (∀ x, IntegrableOn (fun s => a s * ∫ z, affineDensity f θ (u s) x z) T) ∧
      ∀ x i, classicalGradient (fun y => ∫ s in T, a s * ∫ z, affineDensity f θ (u s) y z) x i =
        ∫ s in T, a s * (u s)⁻¹ * ∫ z, affineDensity f (fun y => classicalGradient θ y i) (u s) x z := by
  let μ : Measure (ℝ × Vec d) := (volume.restrict T).prod volume
  let c (q : ℝ × Vec d) := (u q.1)⁻¹
  let b (q : ℝ × Vec d) := q.2 - c q • q.2
  let w (q : ℝ × Vec d) := (a q.1 * ((u q.1) ^ d)⁻¹) * f q.2
  have hc : Measurable c := by unfold c; fun_prop
  have hb : Measurable b := by unfold b; fun_prop
  have hw : Measurable w := by unfold w; fun_prop
  have hc_bound (s : ℝ) (hs : s ∈ T) : 0 ≤ (u s)⁻¹ ∧ (u s)⁻¹ ≤ ε⁻¹ := by
    have hp : 0 < u s := hε.trans_le (hu₂ s hs)
    exact ⟨inv_nonneg.mpr hp.le, inv_anti₀ hε (hu₂ s hs)⟩
  have hcae : ∀ᵐ q ∂μ, ‖c q‖ ≤ ε⁻¹ := by
    have h : ∀ᵐ s ∂volume.restrict T, ‖(u s)⁻¹‖ ≤ ε⁻¹ := by
      filter_upwards [ae_restrict_mem hT] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (hc_bound s hs).1]
      exact (hc_bound s hs).2
    exact Measure.quasiMeasurePreserving_fst.tendsto_ae h
  have hpow : ∀ᵐ s ∂volume.restrict T, ‖((u s) ^ d)⁻¹‖ ≤ (ε⁻¹) ^ d := by
    filter_upwards [ae_restrict_mem hT] with s hs
    rw [← inv_pow, norm_pow, Real.norm_eq_abs, abs_of_nonneg (hc_bound s hs).1]
    exact pow_le_pow_left₀ (hc_bound s hs).1 (hc_bound s hs).2 _
  have hwi : Integrable w μ :=
    (hai.mul_bdd ((hu.pow_const d).inv.aestronglyMeasurable) hpow).mul_prod hfi
  have hInt (x : Vec d) : Integrable (fun q => w q * θ (c q • x + b q)) μ := by
    obtain ⟨B, hB⟩ := hθ.continuous.bounded_above_of_compact_support hθc
    exact hwi.mul_bdd (by have hcon := hθ.continuous; fun_prop) (ae_of_all _ fun q => hB _)
  have hslice (x : Vec d) (s : ℝ) :
      a s * (∫ z, affineDensity f θ (u s) x z) =
        ∫ z, w (s, z) * θ (c (s, z) • x + b (s, z)) := by
    have harg (s : ℝ) (z : Vec d) :
        c (s, z) • x + b (s, z) = z + (u s)⁻¹ • (x - z) := by
      simp only [c, b, smul_sub]
      abel
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    rw [harg]
    simp only [affineDensity, w, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hslice, ← integral_prod _ (hInt _)]
    exact contDiff_integral_affine hw hwi hc hb hcae hθ hθc
  · intro x
    simp_rw [hslice]
    exact (hInt x).integral_prod_left

  · intro x i
    have he (y : Vec d) :
        (∫ s in T, a s * ∫ z, affineDensity f θ (u s) y z) =
          ∫ q, w q * θ (c q • y + b q) ∂μ := by
      simpa only [hslice, μ] using (integral_prod _ (hInt y)).symm
    rw [show (fun y => ∫ s in T, a s * ∫ z, affineDensity f θ (u s) y z) = _ from funext he]
    change fderiv ℝ (fun y => ∫ q, w q * θ (c q • y + b q) ∂μ) x (basisVec i) = _
    rw [fderiv_integral_affine_apply hw hwi hc hb hcae (hθ.of_le (by simp)) hθc]
    let g : Vec d → ℝ := fun y => classicalGradient θ y i
    have hgc : Continuous g := (continuous_apply i).comp
      (PDE.ContDiff.continuous_classicalGradient (hθ.of_le (by simp)))
    have hg : HasCompactSupport g := hθc.fderiv_apply (𝕜 := ℝ) (basisVec i)
    obtain ⟨B, hB⟩ := hgc.bounded_above_of_compact_support hg
    have hgm : Measurable (fun q => g (c q • x + b q)) := by fun_prop
    have hInt' : Integrable (fun q => w q * c q * g (c q • x + b q)) μ :=
      (hwi.mul_bdd hc.aestronglyMeasurable hcae).mul_bdd hgm.aestronglyMeasurable
        (ae_of_all _ fun q => hB _)
    change (∫ q, w q * c q * g (c q • x + b q) ∂μ) = _
    rw [integral_prod _ hInt']
    apply setIntegral_congr_fun hT
    intro s hs
    change (∫ z, w (s, z) * c (s, z) * g (c (s, z) • x + b (s, z))) =
      a s * (u s)⁻¹ * ∫ z, affineDensity f g (u s) x z
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    have harg : c (s, z) • x + b (s, z) = z + (u s)⁻¹ • (x - z) := by
      simp only [c, b, smul_sub]
      abel
    dsimp only
    rw [harg]
    dsimp only [w, c, affineDensity]
    ring

/-- A positive lower bound on the affine parameter gives an
integrable time section when the centre density is compact smooth. -/
theorem integrableOn_affineDensity_slices_of_lowerBound {d : ℕ} {T : Set ℝ}
    {a u : ℝ → ℝ} (ha : Measurable a) (hai : IntegrableOn a T) (hu : Measurable u)
    (hT : MeasurableSet T) {ε : ℝ} (hε : 0 < ε) (hlo : ∀ s ∈ T, ε ≤ u s)
    {f θ : Vec d → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (x : Vec d) :
    IntegrableOn (fun s => a s * ∫ z, affineDensity f θ (u s) x z) T :=
  (contDiff_and_integrable_affineDensity ha hai hu hT hε hlo hf hfi hθ hθc).2.1 x

/-- A positive lower time cutoff allows differentiation in the centre
density inside both the source and time integrals. -/
theorem classicalGradient_affineAverage_of_pos_le {d : ℕ} {T : Set ℝ}
    {a : ℝ → ℝ} (ha : Measurable a) (hai : IntegrableOn a T)
    (hT : MeasurableSet T) {ε : ℝ} (hε : 0 < ε) (hs : ∀ s ∈ T, ε ≤ s)
    {f θ : Vec d → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (x : Vec d) (i : Fin d) :
    classicalGradient (affineAverage T a f θ) x i =
      ∫ s in T, a s * s⁻¹ * ∫ z, affineDensity f (fun y => classicalGradient θ y i) s x z :=
  (contDiff_and_integrable_affineDensity ha hai measurable_id hT hε hs hf hfi hθ hθc).2.2 x i

/-- On the second half, integrating a compact smooth centre density
against an integrable source gives a smooth field. -/
theorem contDiff_affineAverage_of_half_le {d : ℕ} {T : Set ℝ}
    {a : ℝ → ℝ} (ha : Measurable a) (hai : IntegrableOn a T)
    (hT : MeasurableSet T) (hs : ∀ s ∈ T, 1 / 2 ≤ s)
    {f θ : Vec d → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) :
    ContDiff ℝ (⊤ : ℕ∞) (affineAverage T a f θ) :=
  (contDiff_and_integrable_affineDensity ha hai measurable_id hT (by norm_num) hs hf hfi hθ hθc).1

/-- On the first half, integrating against a compact smooth source
gives a smooth field after swapping the two endpoint densities. -/
theorem contDiff_affineAverage_of_le_half {d : ℕ} {T : Set ℝ}
    {a : ℝ → ℝ} (ha : Measurable a) (hai : IntegrableOn a T)
    (hT : MeasurableSet T) (hs : T ⊆ Ioc 0 (1 / 2))
    {f θ : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hθ : Measurable θ) (hθi : Integrable θ) :
    ContDiff ℝ (⊤ : ℕ∞) (affineAverage T a f θ) := by
  have h₁ : ∀ s ∈ T, 1 / 2 ≤ 1 - s := by
    intro s hst
    linarith only [(hs hst).2]
  have hRep (x : Vec d) : affineAverage T a f θ x =
      ∫ s in T, a s * ∫ z, affineDensity θ f (1 - s) x z := by
    unfold affineAverage
    apply setIntegral_congr_fun hT
    intro s hst
    dsimp only
    rw [integral_affineDensity_swap f θ x ⟨(hs hst).1, (hs hst).2.trans_lt (by norm_num)⟩]
  rw [show affineAverage T a f θ = _ from funext hRep]
  exact (contDiff_and_integrable_affineDensity ha hai (measurable_const.sub measurable_id) hT (by norm_num) h₁
    hθ hθi hf hfc).1

/-- On the lower half of the time interval one may differentiate the
source density after interchanging the endpoints. -/
theorem classicalGradient_affineAverage_of_le_half {d : ℕ} {T : Set ℝ}
    {a : ℝ → ℝ} (ha : Measurable a) (hai : IntegrableOn a T)
    (hT : MeasurableSet T) (hs : T ⊆ Ioc 0 (1 / 2))
    {f θ : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hθ : Measurable θ) (hθi : Integrable θ) (x : Vec d) (i : Fin d) :
    classicalGradient (affineAverage T a f θ) x i =
      ∫ s in T, a s * (1 - s)⁻¹ *
        ∫ z, affineDensity θ (fun y => classicalGradient f y i) (1 - s) x z := by
  have h₁ : ∀ s ∈ T, 1 / 2 ≤ 1 - s := by
    intro s hst
    linarith only [(hs hst).2]
  have hRep (y : Vec d) : affineAverage T a f θ y =
      ∫ s in T, a s * ∫ z, affineDensity θ f (1 - s) y z := by
    unfold affineAverage
    apply setIntegral_congr_fun hT
    intro s hst
    dsimp only
    rw [integral_affineDensity_swap f θ y ⟨(hs hst).1, (hs hst).2.trans_lt (by norm_num)⟩]
  rw [show affineAverage T a f θ = _ from funext hRep]
  exact (contDiff_and_integrable_affineDensity ha hai (measurable_const.sub measurable_id)
    hT (by norm_num) h₁ hθ hθi hf hfc).2.2 x i

/-- For smooth compactly supported endpoints, splitting the time interval
at its midpoint is a pointwise identity. -/
theorem affineAverage_eq_add_halves {d : ℕ}
    {a : ℝ → ℝ} (ha : Measurable a) (hai : IntegrableOn a (Ioc 0 1))
    {f θ : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) :
    affineAverage (Ioc 0 1) a f θ =
      affineAverage (Ioc 0 (1 / 2)) a f θ + affineAverage (Ioc (1 / 2) 1) a f θ := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf' : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hF : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hΘ : Integrable θ volume := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hhi := (contDiff_and_integrable_affineDensity ha (hai.mono_set (Ioc_subset_Ioc_left hhalf))
    measurable_id measurableSet_Ioc (by norm_num) (fun s hs => hs.1.le) hf.continuous.measurable hF hθ hθc).2.1
  have hlo : ∀ x : Vec d, IntegrableOn
      (fun s => a s * ∫ z, affineDensity f θ s x z) (Ioc 0 (1 / 2)) := by
    intro x
    have hint := (contDiff_and_integrable_affineDensity ha
      (hai.mono_set (Ioc_subset_Ioc le_rfl hhalf')) (measurable_const.sub measurable_id)
      measurableSet_Ioc (by norm_num) (show ∀ s ∈ Ioc (0 : ℝ) (1 / 2), 1 / 2 ≤ 1 - s from by
        intro s hs; linarith only [hs.2]) hθ.continuous.measurable hΘ hf hfc).2.1 x
    refine hint.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change (a s * ∫ z, affineDensity θ f (1 - s) x z) =
      a s * ∫ z, affineDensity f θ s x z
    rw [integral_affineDensity_swap f θ x ⟨hs.1, hs.2.trans_lt (by norm_num)⟩]
  funext x
  change (∫ s in Ioc (0 : ℝ) 1, a s * ∫ z, affineDensity f θ s x z) = _
  rw [← Ioc_union_Ioc_eq_Ioc hhalf hhalf', setIntegral_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hlo x) (hhi x)]
  rfl

end IsotropicDrift.Foundations.Bogovskii
