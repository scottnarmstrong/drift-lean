/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
import PDEFoundation.Measure.AffineVolume
import PDEFoundation.Sobolev.WeakDerivative.Affine
import PDEFoundation.PDE.DGNM.Bridge

/-!
# Scaling the weak adjoint equation

The reduction in Section 9. The scale convention divides
the rescaled solution by the observation radius, so the rescaled flux is
exactly the pullback of the original flux.
-/

public section

open PDE Set MeasureTheory
open scoped ENNReal Pointwise

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The positive dilation of a centered ball in the `Frozen` ball convention. -/
theorem smul_eBall_zero (d : ℕ) {s r : ℝ} (hs : 0 < s) :
    s • eBall (0 : Vec d) r = eBall 0 (r * s) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne']
  change vecEuclideanNorm (s⁻¹ • x - 0) < r ↔ vecEuclideanNorm (x - 0) < r * s
  rw [sub_zero, sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hs),
    ← div_eq_inv_mul, div_lt_iff₀ hs]

private theorem dilation_preserving {s : ℝ} (hs : 0 < s) (U : Set (Vec d)) :
    MeasurePreserving (fun x : Vec d => s • x)
      (volume.restrict U) (ENNReal.ofReal ((s ^ d)⁻¹) • volume.restrict (s • U)) :=
  ⟨measurable_const_smul _, map_smul_volumeOn_of_pos hs U⟩

/-- Almost-everywhere statements pull back along the dilation of an arbitrary domain. -/
theorem harnack_ae_dilate {s : ℝ} (hs : 0 < s) {U : Set (Vec d)} {P : Vec d → Prop}
    (h : ∀ᵐ x ∂volume.restrict (s • U), P x) :
    ∀ᵐ x ∂volume.restrict U, P (s • x) :=
  (dilation_preserving hs U).quasiMeasurePreserving.ae
    (Measure.ae_smul_measure h (ENNReal.ofReal ((s ^ d)⁻¹)))

/-- MemLp pulls back along the dilation of an arbitrary domain. -/
theorem harnack_memLp_dilate {s : ℝ} (hs : 0 < s) {U : Set (Vec d)}
    {p : ℝ≥0∞} {f : Vec d → ℝ} (hf : MemLp f p (volume.restrict (s • U))) :
    MemLp (fun x => f (s • x)) p (volume.restrict U) :=
  (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (dilation_preserving hs U)

/-- Local Sobolev membership under dilation, with the gradient pulled back
without an amplitude factor. -/
theorem harnack_isW1pLocOn_dilate {s : ℝ} (hs : 0 < s) {U : Set (Vec d)} {p : ℝ≥0∞}
    {h : Vec d → ℝ} {Dh : Vec d → Vec d}
    (hu : IsW1pLocOn (s • U) p h Dh) :
    IsW1pLocOn U p (fun x => s⁻¹ * h (s • x)) (fun x => Dh (s • x)) := by
  have he : s⁻¹ • (s • U) = U := by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  refine ⟨?_, ?_⟩
  · have hG := hu.1.dilate_of_pos (inv_pos.mpr hs)
    simpa only [he, inv_inv] using hG
  · intro C hC hCU
    obtain ⟨hf, hg⟩ := hu.2 (s • C) (hC.image (continuous_const_smul _))
      (Set.smul_set_mono hCU)
    exact ⟨(harnack_memLp_dilate hs hf).const_mul s⁻¹, fun i => harnack_memLp_dilate hs (hg i)⟩

private noncomputable def physicalTest {s : ℝ} (hs : 0 < s) {U : Set (Vec d)}
    (φ : WeakTestFunction U) : WeakTestFunction (s • U) := by
  let f : Vec d → ℝ := fun x => φ.toFun (s⁻¹ • x)
  refine ⟨f, φ.contDiff.comp (contDiff_id.const_smul _), φ.hasCompactSupport.comp_smul
    (inv_ne_zero hs.ne'), ?_⟩
  have hpre : IsClosed ((fun x : Vec d => s⁻¹ • x) ⁻¹' tsupport φ.toFun) :=
    isClosed_closure.preimage (continuous_const_smul _)
  have hS : Function.support f ⊆ (fun x : Vec d => s⁻¹ • x) ⁻¹' tsupport φ.toFun :=
    fun _ hx => subset_closure hx
  apply (closure_minimal hS hpre).trans
  intro x hx
  exact (mem_smul_set_iff_inv_smul_mem₀ hs.ne' U x).mpr (φ.tsupport_subset hx)

private theorem physicalTest_partialDeriv {s : ℝ} (hs : 0 < s) {U : Set (Vec d)}
    (φ : WeakTestFunction U) (i : Fin d) (x : Vec d) :
    (physicalTest hs φ).partialDeriv i (s • x) = s⁻¹ * φ.partialDeriv i x := by
  change fderiv ℝ (fun y => φ.toFun (s⁻¹ • y)) (s • x) (basisVec i) = _
  rw [fderiv_comp_smul, inv_smul_smul₀ hs.ne', smul_apply, smul_eq_mul]
  rfl

/-- The integral formulation of a zero-divergence flux survives change of scale. -/
theorem harnack_weakFlux_dilate {s : ℝ} (hs : 0 < s) {U : Set (Vec d)}
    {J : Vec d → Vec d}
    (hJ : ∀ φ : WeakTestFunction (s • U),
      IntegrableOn (fun x => vecDot (J x) (fun i => φ.partialDeriv i x)) (s • U) ∧
        ∫ x in s • U, vecDot (J x) (fun i => φ.partialDeriv i x) = 0) :
    ∀ φ : WeakTestFunction U,
      IntegrableOn (fun x => vecDot (J (s • x)) (fun i => φ.partialDeriv i x)) U ∧
        ∫ x in U, vecDot (J (s • x)) (fun i => φ.partialDeriv i x) = 0 := by
  intro φ
  let σ := physicalTest hs φ
  let g : Vec d → ℝ := fun x => vecDot (J x) (fun i => σ.partialDeriv i x)
  have hg : IntegrableOn g (s • U) := (hJ σ).1
  have hg₀ : (∫ y in s • U, g y) = 0 := (hJ σ).2
  have he (x : Vec d) : vecDot (J (s • x)) (fun i => φ.partialDeriv i x) = s * g (s • x) := by
    have hi : (fun i => σ.partialDeriv i (s • x)) = s⁻¹ • (fun i => φ.partialDeriv i x) :=
      funext fun i => physicalTest_partialDeriv hs φ i x
    rw [show g (s • x) = vecDot (J (s • x)) _ from rfl, hi,
      PDE.DGNM.vecDot_smul_right, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  simp only [he]
  constructor
  · have hbg : Integrable g (ENNReal.ofReal ((s ^ d)⁻¹) • volume.restrict (s • U)) :=
      hg.smul_measure ENNReal.ofReal_ne_top
    have hp := dilation_preserving hs U
    have hemb : MeasurableEmbedding ((fun x : Vec d => s • x)) :=
      (Homeomorph.smulOfNeZero s hs.ne').measurableEmbedding
    exact ((hp.integrable_comp_emb hemb).mpr hbg).const_mul s
  · rw [integral_const_mul, setIntegral_comp_smul_of_pos hs, hg₀, smul_zero, mul_zero]

/-- A positive-scaled adjoint drift and inversely scaled solution leave the
flux equal to the original flux evaluated at the dilated point. -/
theorem harnack_adjointFlux_dilate {s : ℝ} (hs : 0 < s)
    (a : Vec d → Mat d) (b Dh : Vec d → Vec d) (h : Vec d → ℝ) (x : Vec d) :
    matVecMul (a (s • x)).transpose (Dh (s • x)) + (s⁻¹ * h (s • x)) • (s • b (s • x)) =
      matVecMul (a (s • x)).transpose (Dh (s • x)) + h (s • x) • b (s • x) := by
  rw [smul_smul, mul_comm (s⁻¹ * h (s • x)) s, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

end IsotropicDrift.Construction

end
