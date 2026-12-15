/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.GradientRangeDual
public import PDEFoundation.Sobolev.W1p.RepresentativeGraph
public import PDEFoundation.Sobolev.Mean
public import PDEFoundation.Measure.NormalizedLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Scalar divergence data and a supported flux

Section 4 of an earlier version, (E.4), needs a zero-normal flux for a centered scalar datum.
Sobolev–Poincaré and finite-measure vector duality give a flux estimate
with full Sobolev testing. This result does not require gradient
regularity of the Neumann solution.
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ} {U : Set (Vec d)}

/-- Read an element of the closed Sobolev graph as concrete representatives. -/
private noncomputable def graphRepresentative {s : ℝ≥0∞} [Fact (1 ≤ s)] (u : W1pGraph U s) :
    W1pFunction U s where
  toFun := u.1.1
  grad := fun x => (u.1.2 x).toVec
  memLp := Lp.memLp _
  gradMemLp := fun i =>
    (Lp.memLp (hilbertVectorLpCoord U s i u.1.2)).ae_eq
      (coeFn_hilbertVectorLpCoord U s i u.1.2)
  hasWeakGradient := fun i => by
    rw [hasWeakPartialDerivOn_iff_forall_testFunction]
    intro φ
    exact eq_neg_iff_add_eq_zero.mpr
      ((mem_weakGradientGraph_iff_integral u.1).mp u.2 i φ)

/-- A centered Sobolev estimate on the datum's subset gives a zero-normal
vector field on the enclosing gradient domain. All Sobolev tests on the
gradient domain see the same pairing with the scalar datum. -/
theorem exists_flux_of_centered_sobolevOn
    (hUfin : volume U < ∞) {A : Set (Vec d)} (hAU : A ⊆ U) {q h a : ℝ} (hq : 1 < q) (hha : h.HolderConjugate a)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hP : ∀ u : W1pFunction U (ENNReal.ofReal (q / (q - 1))),
      ∃ c : ℝ, eLpNormOn A (ENNReal.ofReal a) (fun x => u x - c) ≤
        C * euclideanFieldELpNormOn U (ENNReal.ofReal (q / (q - 1))) u.grad)
    {g : Vec d → ℝ} (hg : MemLpOn A (ENNReal.ofReal h) g) (hg₀ : MeanZeroOn A g) :
    ∃ w : Vec d → Vec d, GradMemLpOn U (ENNReal.ofReal q) w ∧
      euclideanFieldELpNormOn U (ENNReal.ofReal q) w ≤ C * eLpNormOn A (ENNReal.ofReal h) g ∧
      ∀ u : W1pFunction U (ENNReal.ofReal (q / (q - 1))),
        (∫ x in U, vecDot (w x) (u.grad x)) = ∫ x in A, g x * u x := by
  classical
  let s := ENNReal.ofReal (q / (q - 1))
  let μ := volumeOn U
  let σ := volumeOn A
  let Q := ENNReal.ofReal q
  let H := ENNReal.ofReal h
  let P := ENNReal.ofReal a
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hUfin.ne
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr ((measure_mono hAU).trans_lt hUfin).ne
  have hσ : σ ≤ μ := Measure.restrict_mono_set _ hAU
  let : Fact (1 ≤ s) :=
    ⟨ENNReal.one_le_ofReal.mpr (Real.HolderConjugate.conjExponent hq).symm.lt.le⟩
  let : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  have : ENNReal.HolderConjugate H P := hha.ennrealOfReal
  let V := W1pGraph U s
  let G : V →ₗ[ℝ] Lp (HilbertVec d) s μ :=
    (LinearMap.snd ℝ (Lp ℝ s μ) (Lp (HilbertVec d) s μ)).comp
      (weakGradientGraph U s).toSubmodule.subtype
  have hnorm (u : V) :
      euclideanFieldELpNormOn U s (graphRepresentative u).grad = eLpNorm (G u) s μ := by
    change eLpNorm (fun x => vecEuclideanNorm ((G u x).toVec)) s μ = _
    simp_rw [← HilbertVec.norm_eq_vecEuclideanNorm]
    exact eLpNorm_norm _ (Lp.aestronglyMeasurable (G u))
  have hVal (u : V) :
      ∃ c : ℝ, eLpNorm (fun x => u.1.1 x - c) P σ ≤ C * eLpNorm (G u) s μ := by
    obtain ⟨c, hc⟩ := hP (graphRepresentative u)
    exact ⟨c, hc.trans_eq (congrArg (C * ·) (hnorm u))⟩
  have hmemShift (u : V) {c : ℝ}
      (hc : eLpNorm (fun x => u.1.1 x - c) P σ ≤ C * eLpNorm (G u) s μ) :
      MemLp (fun x => u.1.1 x - c) P σ :=
    hc.trans_lt (ENNReal.mul_lt_top hC.lt_top (Lp.memLp (G u)).eLpNorm_lt_top)
  have hmem (u : V) : MemLp (u.1.1 : Vec d → ℝ) P σ := by
    obtain ⟨c, hc⟩ := hVal u
    exact ((hmemShift u hc).add (memLp_const c)).ae_eq
      (.of_forall fun x => sub_add_cancel _ _)
  have hint (u : V) : Integrable (fun x => g x * u.1.1 x) σ :=
    memLp_one_iff_integrable.mp (hg.fun_mul (hmem u))
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ x, g x * u.1.1 x ∂σ
      map_add' := fun u v => by
        calc
          _ = ∫ x, (g x * u.1.1 x + g x * v.1.1 x) ∂σ := by
            apply integral_congr_ae
            filter_upwards [(Lp.coeFn_add u.1.1 v.1.1).filter_mono (ae_mono hσ)] with x hx
            change g x * (u.1.1 + v.1.1) x = _
            rw [hx, Pi.add_apply, mul_add]
          _ = _ := integral_add (hint u) (hint v)
      map_smul' := fun c u => by
        calc
          _ = ∫ x, c • (g x * u.1.1 x) ∂σ := by
            apply integral_congr_ae
            filter_upwards [(Lp.coeFn_smul c u.1.1).filter_mono (ae_mono hσ)] with x hx
            change g x * (c • u.1.1) x = _
            rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
            ring
          _ = _ := integral_smul c _ }
  have hdatum : Integrable g σ := hg.integrable (ENNReal.one_le_ofReal.mpr hha.lt.le)
  have hbound (u : V) : ‖L u‖ ≤ (C * eLpNorm g H σ).toReal * ‖G u‖ := by
    obtain ⟨c, hc⟩ := hVal u
    have hm := hmemShift u hc
    let f := fun x => u.1.1 x - c
    have hI : L u = ∫ x, g x * f x ∂σ := by
      change (∫ x, g x * u.1.1 x ∂σ) = _
      simp only [f, mul_sub]
      rw [integral_sub (hint u) (hdatum.mul_const _), integral_mul_const, hg₀, zero_mul, sub_zero]
    have hpair : eLpNorm (g • f) 1 σ ≤ eLpNorm g H σ * eLpNorm f P σ :=
      eLpNorm_smul_le_mul_eLpNorm hg.aestronglyMeasurable hm.aestronglyMeasurable
    have hb : ‖L u‖ₑ ≤ (C * eLpNorm g H σ) * eLpNorm (G u) s μ := by
      rw [hI]
      calc
        _ ≤ eLpNorm (g • f) 1 σ :=
          (enorm_integral_le_lintegral_enorm _).trans_eq
            (eLpNorm_one_eq_lintegral_enorm (hg.smul (r := 1) hm).aestronglyMeasurable).symm
        _ ≤ _ := hpair.trans (by
          rw [mul_comm C, mul_assoc]
          exact mul_le_mul_right hc _)
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hg.eLpNorm_lt_top.ne) (Lp.memLp (G u)).eLpNorm_lt_top.ne) hb
    simpa only [ENNReal.toReal_mul, toReal_enorm, Lp.norm_def] using hreal
  obtain ⟨D, hD, hDn⟩ := exists_extension_of_norm_le_image G L ENNReal.toReal_nonneg hbound
  obtain ⟨W, hW, hWnorm⟩ := Internal.exists_hilbertVectorLp_dual_density hq D
  let w : Vec d → Vec d := fun x => (W x).toVec
  have hw : GradMemLpOn U Q w := fun i =>
    (Lp.memLp (hilbertVectorLpCoord U Q i W)).ae_eq (coeFn_hilbertVectorLpCoord U Q i W)
  refine ⟨w, hw, ?_, ?_⟩
  · have he : euclideanFieldELpNormOn U Q w = eLpNorm W Q μ := by
      change eLpNorm (fun x => vecEuclideanNorm ((W x).toVec)) Q μ = _
      simp_rw [← HilbertVec.norm_eq_vecEuclideanNorm]
      exact eLpNorm_norm _ (Lp.aestronglyMeasurable W)
    rw [he]
    apply (ENNReal.toReal_le_toReal (Lp.memLp W).eLpNorm_lt_top.ne (ENNReal.mul_ne_top hC hg.eLpNorm_lt_top.ne)).mp
    exact hWnorm.trans_le hDn
  · intro u
    let v : V := u.toW1pGraph
    have hv := hD v
    rw [hW] at hv
    have hcoe := u.coeFn_toW1pGraph_snd
    have hgrad : (∫ x, inner ℝ (W x) (G v x) ∂μ) =
        ∫ x, vecDot (w x) (u.grad x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hcoe] with x hx
      change inner ℝ (W x) (v.1.2 x) = _
      rw [hx]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toHilbertVecField_apply,
        HilbertVec.toVec_apply, w, vecDot]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    have hfun : L v = ∫ x, g x * u x ∂σ := by
      apply integral_congr_ae
      filter_upwards [u.coeFn_toW1pGraph_fst.filter_mono (ae_mono hσ)] with x hx
      exact congrArg (g x * ·) hx
    exact hgrad.symm.trans (hv.trans hfun)

/-- A centered Sobolev estimate at the data's dual exponent gives a zero-normal
vector field with the dual norm bound. The diverging field is tested against
every Sobolev function on the domain, including tests with nonzero trace. -/
theorem exists_flux_of_centered_sobolev
    (hUfin : volume U < ∞) {q h a : ℝ} (hq : 1 < q) (hha : h.HolderConjugate a)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hP : ∀ u : W1pFunction U (ENNReal.ofReal (q / (q - 1))),
      ∃ c : ℝ, eLpNormOn U (ENNReal.ofReal a) (fun x => u x - c) ≤
        C * euclideanFieldELpNormOn U (ENNReal.ofReal (q / (q - 1))) u.grad)
    {g : Vec d → ℝ} (hg : MemLpOn U (ENNReal.ofReal h) g) (hg₀ : MeanZeroOn U g) :
    ∃ w : Vec d → Vec d, GradMemLpOn U (ENNReal.ofReal q) w ∧
      euclideanFieldELpNormOn U (ENNReal.ofReal q) w ≤ C * eLpNormOn U (ENNReal.ofReal h) g ∧
      ∀ u : W1pFunction U (ENNReal.ofReal (q / (q - 1))),
        (∫ x in U, vecDot (w x) (u.grad x)) = ∫ x in U, g x * u x :=
  exists_flux_of_centered_sobolevOn hUfin subset_rfl hq hha hC hP hg hg₀

end IsotropicDrift.Foundations.Poincare
