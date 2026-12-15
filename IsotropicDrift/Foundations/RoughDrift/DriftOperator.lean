/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Graph
public import PDEFoundation.Sobolev.H1.CoefficientGradientAction

/-!
# The compact drift map into the energy dual

The operator `D` of Lemma `l.rough`(i): it factors through `w ↦ e·∇w ∈ L^{2d/(d+1)}` and the
adjoint of a compact Sobolev embedding.
-/

public section

open PDE MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.RoughDrift

noncomputable section

variable {d : ℕ} {U : Set (Vec d)} {b : Vec d → Vec d}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem vecDot_add_right (x y z : Vec d) :
    vecDot x (y + z) = vecDot x y + vecDot x z := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem vecDot_smul_right (x y : Vec d) (c : ℝ) :
    vecDot x (c • y) = c • vecDot x y := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private def dotDrift (hd : 3 ≤ d) (hb : MemDriftLpOn U b)
    (G : HilbertVectorLp U 2) : ScalarLp U (productExponent d) :=
  (memLp_vecDot_drift_and_eLpNorm_le hd hb (nativeRepresentative_memVectorL2On G)).1.toLp
    (fun x => vecDot (b x) (nativeRepresentative G x))

private theorem dotDrift_ae (hd : 3 ≤ d) (hb : MemDriftLpOn U b) (G : HilbertVectorLp U 2) :
    ⇑(dotDrift hd hb G) =ᵐ[volumeOn U]
      fun x => vecDot (b x) (nativeRepresentative G x) :=
  (memLp_vecDot_drift_and_eLpNorm_le hd hb (nativeRepresentative_memVectorL2On G)).1.coeFn_toLp

private def dotDriftLinear (hd : 3 ≤ d) (hb : MemDriftLpOn U b) :
    HilbertVectorLp U 2 →ₗ[ℝ] ScalarLp U (productExponent d) where
  toFun := dotDrift hd hb
  map_add' G H := by
    apply Lp.ext
    filter_upwards [dotDrift_ae hd hb (G + H), dotDrift_ae hd hb G, dotDrift_ae hd hb H,
      Lp.coeFn_add G H, Lp.coeFn_add (dotDrift hd hb G) (dotDrift hd hb H)]
      with x hGH hG hH hAdd hSum
    rw [hGH, hSum, Pi.add_apply, hG, hH]
    simp only [nativeRepresentative, hAdd, Pi.add_apply, HilbertVec.toVec,
      WithLp.ofLp_add, vecDot_add_right]
  map_smul' c G := by
    apply Lp.ext
    filter_upwards [dotDrift_ae hd hb (c • G), dotDrift_ae hd hb G,
      Lp.coeFn_smul c G, Lp.coeFn_smul c (dotDrift hd hb G)]
      with x hcG hG hSmul hProd
    rw [RingHom.id_apply, hcG, hProd, Pi.smul_apply, hG]
    simp only [nativeRepresentative, hSmul, Pi.smul_apply, HilbertVec.toVec,
      WithLp.ofLp_smul, vecDot_smul_right]

private theorem norm_dotDrift_le (hd : 3 ≤ d) (hb : MemDriftLpOn U b) (G : HilbertVectorLp U 2) :
    ‖dotDrift hd hb G‖ ≤ (euclideanFieldELpNormOn U (driftExponent d) b).toReal * ‖G‖ := by
  have hG := nativeRepresentative_memVectorL2On G
  have h := memLp_vecDot_drift_and_eLpNorm_le hd hb hG
  change ‖h.1.toLp (fun x => vecDot (b x) (nativeRepresentative G x))‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  have hgrad : euclideanFieldELpNormOn U 2 (nativeRepresentative G) =
      eLpNorm G 2 (volumeOn U) := by
    change eLpNorm (fun x => vecEuclideanNorm (nativeRepresentative G x)) 2 (volumeOn U) = _
    rw [← eLpNorm_norm (⇑G) (Lp.aestronglyMeasurable G)]
    exact eLpNorm_congr_ae (Filter.Eventually.of_forall
      fun x => (HilbertVec.norm_eq_vecEuclideanNorm (G x)).symm)
  rw [← hgrad, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hb.2.eLpNorm_ne_top
    hG.memLp_vecEuclideanNorm.eLpNorm_ne_top) h.2

/-- Contraction with a fixed drift maps Euclidean vector `L²` continuously into
`L^{2d/(d+1)}`. -/
def dotDriftCLM (hd : 3 ≤ d) (hb : MemDriftLpOn U b) :
    let _ := fact_productExponent hd
    HilbertVectorLp U 2 →L[ℝ] ScalarLp U (productExponent d) := by
  letI := fact_productExponent hd
  exact (dotDriftLinear hd hb).mkContinuous _ (norm_dotDrift_le hd hb)

/-- The contraction has operator norm bounded by the Euclidean drift norm. -/
theorem norm_dotDriftCLM_le (hd : 3 ≤ d) (hb : MemDriftLpOn U b) :
    let _ := fact_productExponent hd
    ‖dotDriftCLM hd hb‖ ≤ (euclideanFieldELpNormOn U (driftExponent d) b).toReal := by
  let := fact_productExponent hd
  exact ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg (norm_dotDrift_le hd hb)

/-- The contraction acts by the native vector dot product almost everywhere. -/
theorem coeFn_dotDriftCLM (hd : 3 ≤ d) (hb : MemDriftLpOn U b) (G : HilbertVectorLp U 2) :
    ⇑(dotDriftCLM hd hb G) =ᵐ[volumeOn U]
      fun x => vecDot (b x) (nativeRepresentative G x) :=
  dotDrift_ae hd hb G

/-- On an energy gradient representative, the contraction is the pointwise dot product. -/
theorem coeFn_dotDriftCLM_toHilbertVectorLp (hd : 3 ≤ d) (hb : MemDriftLpOn U b)
    {G : Vec d → Vec d} (hG : MemVectorL2On U G) :
    ⇑(dotDriftCLM hd hb hG.toHilbertVectorLp) =ᵐ[volumeOn U] fun x => vecDot (b x) (G x) := by
  filter_upwards [coeFn_dotDriftCLM hd hb hG.toHilbertVectorLp, hG.coeFn_toHilbertVectorLp]
    with x hx hxG
  rw [hx]
  unfold nativeRepresentative
  rw [hxG]
  rfl

/-- The subcritical test inclusion induces a bounded pairing into the energy dual. -/
def driftTestPairing (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    [Fact (1 ≤ productExponent d)] :
    ScalarLp U (productExponent d) →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ := by
  letI := fact_testExponent hd
  exact (ContinuousLinearMap.precomp ℝ
    (Rellich.h10HilbertToLp hd hU hUB (testExponent_lt_twoStar hd))).comp
    (scalarLpDualPairing U (testExponent d)).flip

/-- An energy gradient defines a primal drift functional in the energy dual. -/
@[expose] def driftIntoDual (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    (hb : MemDriftLpOn U b) :
    HilbertVectorLp U 2 →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ := by
  letI := fact_productExponent hd
  exact (driftTestPairing hd hU hUB).comp (dotDriftCLM hd hb)

/-- The drift functional on representatives is the weak drift integral. -/
theorem driftIntoDual_apply (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    (hb : MemDriftLpOn U b) {G : Vec d → Vec d} (hG : MemVectorL2On U G) (v : H10Function U) :
    driftIntoDual hd hU hUB hb hG.toHilbertVectorLp (toH10HilbertGraph hU v) =
      ∫ x in U, vecDot (b x) (G x) * v.toH1Function x := by
  let := fact_testExponent hd
  let := fact_productExponent hd
  rw [driftIntoDual, ContinuousLinearMap.comp_apply, driftTestPairing, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    scalarLpDualPairing_apply_eq_integral]
  apply integral_congr_ae
  filter_upwards [coeFn_h10HilbertToLp_toH10HilbertGraph hd hU hUB (testExponent_lt_twoStar hd) v,
    coeFn_dotDriftCLM_toHilbertVectorLp hd hb hG] with x hx hDx
  rw [hx, hDx, mul_comm]

/-- The drift term is a continuous bilinear form on zero-trace energy functions. -/
@[expose] def driftForm (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    (hb : MemDriftLpOn U b) :
    Rellich.H10HilbertGraph hU →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ :=
  (driftIntoDual hd hU hUB hb).comp (h10Gradient hU)

/-- Rellich and Schauder make the drift a compact operator into the energy dual. -/
theorem isCompactOperator_driftForm (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hb : MemDriftLpOn U b) :
    IsCompactOperator (driftForm hd hU hUB hb) := by
  let := fact_testExponent hd
  let := fact_productExponent hd
  have hK : IsCompactOperator (driftTestPairing hd hU hUB) :=
    Rellich.isCompactOperator_dualPairing_h10HilbertToLp hd hU hUB (testExponent_lt_twoStar hd)
  exact (hK.comp_clm (dotDriftCLM hd hb)).comp_clm (h10Gradient hU)

end

end IsotropicDrift.Foundations.RoughDrift
