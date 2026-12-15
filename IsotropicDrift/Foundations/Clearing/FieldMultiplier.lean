/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.ProjectionClosedGraph

/-!
# Bounded coefficients on native field spaces

Section 4 of an earlier version, proof step `e.annular.8`. A coefficient
that is pointwise bounded in the Euclidean operator norm induces
compatible bounded multiplication operators on the energy and
higher-exponent field spaces.
-/

public section

open Set MeasureTheory PDE Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open Neumann

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

private noncomputable def mulField (A : Vec d → (Vec d →L[ℝ] Vec d))
    (v : Vec d → HilbertVec d) (x : Vec d) : HilbertVec d :=
  (A x (v x).toVec).toHilbertVec

private theorem memLp_mulField
    {A : Vec d → (Vec d →L[ℝ] Vec d)} (hA : AEStronglyMeasurable A (volumeOn U))
    {δ : ℝ} (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v)
    {v : Vec d → HilbertVec d} (hv : MemLp v p (volumeOn U)) :
    MemLp (mulField A v) p (volumeOn U) := by
  have hv' : AEStronglyMeasurable (fun x => (v x).toVec) (volumeOn U) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp_aestronglyMeasurable hv.aestronglyMeasurable
  have hc : Continuous (fun t : (Vec d →L[ℝ] Vec d) × Vec d => t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  have hprod : AEStronglyMeasurable (fun x => A x ((v x).toVec)) (volumeOn U) :=
    hc.comp_aestronglyMeasurable (hA.prodMk hv')
  have hm : AEStronglyMeasurable (mulField A v) (volumeOn U) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_aestronglyMeasurable hprod
  apply hv.of_le_mul hm
  filter_upwards [hbound] with x hx
  simpa only [mulField, HilbertVec.norm_eq_vecEuclideanNorm, HilbertVec.toVec_toHilbertVec] using hx (v x).toVec

private theorem norm_mulField_le {A : Vec d → (Vec d →L[ℝ] Vec d)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v)
    (v : HilbertVectorLp U p)
    (hv : MemLp (mulField A v) p (volumeOn U)) :
    ‖hv.toLp (mulField A v)‖ ≤ δ * ‖v‖ := by
  have hn : eLpNorm (mulField A v) p (volumeOn U) ≤ ENNReal.ofReal δ * eLpNorm v p (volumeOn U) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hv.aestronglyMeasurable (by
      filter_upwards [hbound] with x hx
      simpa only [mulField, HilbertVec.norm_eq_vecEuclideanNorm, HilbertVec.toVec_toHilbertVec] using hx (v x).toVec) p
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hv),
    ← ENNReal.toReal_ofReal hδ, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (MeasureTheory.Lp.eLpNorm_ne_top v)) hn

private noncomputable def fieldMulValue
    (A : Vec d → (Vec d →L[ℝ] Vec d)) (hA : AEStronglyMeasurable A (volumeOn U))
    {δ : ℝ} (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v)
    (v : HilbertVectorLp U p) : HilbertVectorLp U p :=
  (memLp_mulField hA hbound (MeasureTheory.Lp.memLp v)).toLp (mulField A v)

private theorem fieldMulValue_ae_eq
    {A : Vec d → (Vec d →L[ℝ] Vec d)} (hA : AEStronglyMeasurable A (volumeOn U))
    {δ : ℝ} (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v)
    (v : HilbertVectorLp U p) :
    ⇑(fieldMulValue A hA hbound v) =ᵐ[volumeOn U] mulField A v :=
  MemLp.coeFn_toLp _

private noncomputable def fieldMulLinear
    (A : Vec d → (Vec d →L[ℝ] Vec d)) (hA : AEStronglyMeasurable A (volumeOn U))
    {δ : ℝ} (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v) :
    HilbertVectorLp U p →ₗ[ℝ] HilbertVectorLp U p := by
  let m : HilbertVectorLp U p → HilbertVectorLp U p := fieldMulValue A hA hbound
  have hm := fieldMulValue_ae_eq (p := p) hA hbound
  refine { toFun := m, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    apply MeasureTheory.Lp.ext
    filter_upwards [hm (f + g), hm f, hm g, Lp.coeFn_add f g, Lp.coeFn_add (m f) (m g)]
      with x hfg hf hg hfg' hout
    change m (f + g) x = (m f + m g) x
    rw [hfg, hout, Pi.add_apply, hf, hg]
    change (A x ((f + g) x).toVec).toHilbertVec = _
    rw [show (f + g) x = f x + g x from hfg']
    exact congrArg Vec.toHilbertVec (map_add (A x) (f x).toVec (g x).toVec)
  · intro c f
    apply MeasureTheory.Lp.ext
    filter_upwards [hm (c • f), hm f, Lp.coeFn_smul c f, Lp.coeFn_smul c (m f)]
      with x hcf hf hcf' hout
    change m (c • f) x = (c • m f) x
    rw [hcf, hout, Pi.smul_apply, hf]
    change (A x ((c • f) x).toVec).toHilbertVec = _
    rw [show (c • f) x = c • f x from hcf']
    exact congrArg Vec.toHilbertVec (map_smul (A x) c (f x).toVec)

private theorem fieldMulLinear_apply
    {A : Vec d → (Vec d →L[ℝ] Vec d)} (hA : AEStronglyMeasurable A (volumeOn U))
    {δ : ℝ} (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v)
    (v : HilbertVectorLp U p) :
    fieldMulLinear A hA hbound v = fieldMulValue A hA hbound v := rfl

private theorem norm_fieldMulValue_le
    {A : Vec d → (Vec d →L[ℝ] Vec d)} (hA : AEStronglyMeasurable A (volumeOn U))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v)
    (v : HilbertVectorLp U p) :
    ‖fieldMulValue A hA hbound v‖ ≤ δ * ‖v‖ :=
  norm_mulField_le hδ hbound v (memLp_mulField hA hbound (MeasureTheory.Lp.memLp v))

private theorem norm_fieldMulLinear_le
    {A : Vec d → (Vec d →L[ℝ] Vec d)} (hA : AEStronglyMeasurable A (volumeOn U))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v)
    (v : HilbertVectorLp U p) :
    ‖fieldMulLinear A hA hbound v‖ ≤ δ * ‖v‖ := by
  rw [fieldMulLinear_apply]
  exact norm_fieldMulValue_le hA hδ hbound v

/-- Multiplication by an essentially bounded native coefficient field
preserves each Lebesgue space and has the coefficient's norm bound. -/
noncomputable def fieldMultiplier [Fact (1 ≤ p)]
    (A : Vec d → (Vec d →L[ℝ] Vec d)) (hA : AEStronglyMeasurable A (volumeOn U))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v) :
    HilbertVectorLp U p →L[ℝ] HilbertVectorLp U p :=
  (fieldMulLinear (p := p) A hA hbound).mkContinuous δ (norm_fieldMulLinear_le hA hδ hbound)

/-- The Lebesgue-space multiplier acts pointwise almost everywhere. -/
theorem fieldMultiplier_ae_eq [Fact (1 ≤ p)]
    {A : Vec d → (Vec d →L[ℝ] Vec d)} (hA : AEStronglyMeasurable A (volumeOn U))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v)
    (v : HilbertVectorLp U p) :
    (fieldMultiplier A hA hδ hbound v : Vec d → HilbertVec d) =ᵐ[volumeOn U]
      fun x => (A x (v x).toVec).toHilbertVec := by
  change (fieldMulLinear A hA hbound v : Vec d → HilbertVec d) =ᵐ[volumeOn U] mulField A v
  rw [fieldMulLinear_apply]
  exact fieldMulValue_ae_eq hA hbound v

/-- The operator norm of the multiplier is bounded by the pointwise
coefficient bound. -/
theorem norm_fieldMultiplier_le [Fact (1 ≤ p)]
    {A : Vec d → (Vec d →L[ℝ] Vec d)} (hA : AEStronglyMeasurable A (volumeOn U))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v) :
    ‖fieldMultiplier (p := p) A hA hδ hbound‖ ≤ δ :=
  (fieldMulLinear (p := p) A hA hbound).mkContinuous_norm_le hδ (norm_fieldMulLinear_le hA hδ hbound)

/-- Pointwise multiplication commutes with the finite-volume energy inclusion. -/
theorem lpInclusion_comp_fieldMultiplier [IsFiniteMeasure (volumeOn U)] {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 2 ≤ q)
    {A : Vec d → (Vec d →L[ℝ] Vec d)} (hA : AEStronglyMeasurable A (volumeOn U))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ᵐ x ∂volumeOn U, ∀ v, vecEuclideanNorm (A x v) ≤ δ * vecEuclideanNorm v) :
    (lpInclusion hq).comp (fieldMultiplier A hA hδ hbound) =
      (fieldMultiplier (p := 2) A hA hδ hbound).comp (lpInclusion hq) := by
  ext1 v
  apply MeasureTheory.Lp.ext
  change ⇑(lpInclusion hq (fieldMultiplier A hA hδ hbound v)) =ᵐ[volumeOn U]
    ⇑(fieldMultiplier (p := 2) A hA hδ hbound (lpInclusion hq v))
  rw [lpInclusion_coeFn]
  refine (fieldMultiplier_ae_eq hA hδ hbound v).trans ?_
  have h := (fieldMultiplier_ae_eq hA hδ hbound (lpInclusion hq v)).symm
  rwa [lpInclusion_coeFn] at h

end IsotropicDrift.Foundations.Clearing
