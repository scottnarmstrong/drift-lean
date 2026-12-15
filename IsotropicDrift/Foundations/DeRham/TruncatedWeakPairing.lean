/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.TruncatedDerivativeLp
public import PDEFoundation.Measure.LpPairingNorm
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Integration by parts for the finite ray

This supplies the testing bound before removing the cutoff.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The finite-ray potential is supported in the same segment region
as the full potential. -/
theorem tsupport_truncatedRayComponent_subset {d : ℕ} {θ f : Vec d → ℝ}
    (hθ : HasCompactSupport θ) (hf : HasCompactSupport f)
    (K : Set (Vec d)) (V : ℝ) (i : Fin d) :
    tsupport (truncatedRayComponent θ f K V i) ⊆ segmentRegion (tsupport θ) (tsupport f) := by
  apply closure_minimal _ (isCompact_segmentRegion hθ.isCompact hf.isCompact).isClosed
  intro x hx
  by_contra h
  apply hx
  unfold truncatedRayComponent
  apply integral_eq_zero_of_ae
  have hae : ∀ᵐ t : ℝ × Vec d ∂((volume.restrict (Ioc 0 V)).prod (volume.restrict K)),
      t.1 ∈ Ioc 0 V :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => ae_of_all _ fun _ => h)
  filter_upwards [hae] with p hp
  by_cases hz : p.2 ∈ tsupport f
  · have hy : x + p.1 • (x - p.2) ∉ tsupport θ := fun hy =>
      h ⟨_, hy, _, hz, mem_segment_ray x p.2 hp.1.le⟩
    simp only [image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul, Pi.zero_apply]
  · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero, Pi.zero_apply]

/-- Compactly supported finite-ray integration by parts and Hölder on the
fixed enclosing ball. -/
theorem norm_integral_truncatedRayComponent_mul_fderiv_le {d : ℕ} {θ f φ : Vec d → ℝ}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) (hf : Integrable f)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {K : Set (Vec d)} (hK : IsCompact K) (hf₀ : ∀ z ∉ K, f z = 0)
    {c : Vec d} {R V : ℝ} (hθB : tsupport θ ⊆ euclideanBall c R)
    (hfB : tsupport f ⊆ euclideanBall c R) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (i k : Fin d)
    (hbound : eLpNorm (fun x => fderiv ℝ (truncatedRayComponent θ f K V i) x (basisVec k)) p
      (volume.restrict (euclideanBall c R)) < ⊤) :
    ‖∫ x, truncatedRayComponent θ f K V i x * fderiv ℝ φ x (basisVec k)‖ ≤
      (eLpNorm (fun x => fderiv ℝ (truncatedRayComponent θ f K V i) x (basisVec k)) p
        (volume.restrict (euclideanBall c R))).toReal *
      (eLpNorm φ q (volume.restrict (euclideanBall c R))).toReal := by
  let U := euclideanBall c R
  let μ := (volume : Measure (Vec d)).restrict U
  let T := truncatedRayComponent θ f K V i
  let D := fun x => fderiv ℝ T x (basisVec k)
  have hfc : HasCompactSupport f := HasCompactSupport.intro hK hf₀
  have hseg := isCompact_segmentRegion hθc.isCompact hfc.isCompact
  have hS : tsupport T ⊆ segmentRegion (tsupport θ) (tsupport f) :=
    tsupport_truncatedRayComponent_subset hθc hfc K V i
  have hTc : HasCompactSupport T := hseg.of_isClosed_subset isClosed_closure hS
  have hTU : tsupport T ⊆ U := fun x hx => by
    obtain ⟨y, hy, z, hz, hseg⟩ := hS hx
    exact (convex_euclideanBall c R).segment_subset (hθB hy) (hfB hz) hseg
  have hTD : Differentiable ℝ T := fun x =>
    (differentiableAt_truncatedRayComponent_and_fderiv_eq hθ hf hK i x).1
  have hDp : MemLp D p μ := hbound
  have hφq : MemLp φ q μ := (hφ.continuous.memLp_of_hasCompactSupport hφc (μ := volume)).mono_measure
    Measure.restrict_le_self
  let DL := hDp.toLp D
  let φL := hφq.toLp φ
  have hEq : (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q DL φL = ∫ x, D x * φ x ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hDp.coeFn_toLp, hφq.coeFn_toLp] with x hx hy
    rw [hx, hy]
    rfl
  have hprod : Integrable (fun x => D x * φ x) μ :=
    hDp.integrable_mul hφq
  have hzero (x : Vec d) (hx : x ∉ U) : D x * φ x = 0 := by
    simp only [D, fderiv_of_notMem_tsupport ℝ (fun h => hx (hTU h)), zero_apply, zero_mul]
  have hprod' : Integrable (fun x => D x * φ x) :=
    (show IntegrableOn (fun x => D x * φ x) U volume from hprod).integrable_of_forall_notMem_eq_zero hzero
  have hφD : Continuous (fun x => fderiv ℝ φ x (basisVec k)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := T) (g := φ) (v := basisVec k) hprod'
    ((hTD.continuous.mul hφD).integrable_of_hasCompactSupport hTc.mul_right)
    ((hTD.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hTc.mul_right)
    (fun x _ => hTD x) (fun x _ => hφ.differentiable one_ne_zero x)
  rw [show (∫ x, T x * fderiv ℝ φ x (basisVec k)) =
    -∫ x, D x * φ x from hIBP, norm_neg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← hEq]
  have hh := ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q DL).le_opNorm φL
  exact hh.trans (by
    simpa only [DL, φL, Lp.norm_toLp] using
      mul_le_mul_of_nonneg_right (norm_scalarLpPairing_le DL) (norm_nonneg φL))

end IsotropicDrift.Foundations.DeRham
