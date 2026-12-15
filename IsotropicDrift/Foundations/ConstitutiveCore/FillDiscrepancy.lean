/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CutFill
public import PDEFoundation.Sobolev.H1.Algebra
import IsotropicDrift.Foundations.ConstitutiveCore.PiecePoincare
import IsotropicDrift.Foundations.ConstitutiveCore.L2Sizes
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# The scalar discrepancy of the cut fill

The correcting function has zero trace on the cut components. Its
Poincaré length is their diameter, at most eight times the largest
expanded radius (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

/-- The componentwise Poincaré estimate for the cut-fill correction in
Section 11, before inserting the global ellipticity and energy estimates. -/
theorem exists_constitutive_fill_discrepancy_estimate (hd : 2 ≤ d) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {κ : KitConstants d} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}
        {kit : Kit d} {U : Set (Vec d)}, κ.Standing p → FillIISpec κ p kit.fillComp →
      IsAdmissibleHierarchy p.S N H → IsFillWindow U → Bornology.IsBounded U →
      ∀ {g : ℝ}, 0 ≤ g → g ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ g * (cRad d * γ.radius)) →
      ∀ G V W : H1Function U, IsW10pIn 2 U (V - G).toFun (V - G).grad →
      W.toFun = (fun x => G.toFun x + cutFill kit H U (V - G).toFun x) →
      Real.sqrt (∫ x in U, (V.toFun x - W.toFun x) ^ 2) ≤
        B * uStar H U * (Real.sqrt (∫ x in U, vecNormSq (V.grad x)) +
          Real.sqrt (∫ x in U, vecNormSq (W.grad x))) := by
  obtain ⟨B, hB, hP⟩ := exists_poincare_cutComponents hd
  refine ⟨B, hB, ?_⟩
  intro κ p N H kit U hstand hfill hH hU hUb g hg hg' hgap G V W hz hW
  let D := U ∩ fillComponents H U
  have hD : IsOpen D := hU.1.inter isOpen_fillComponents
  have hDU : D ⊆ U := inter_subset_left
  have hfin := finite_labelsInside_fillComponents hH hUb hg hg' hgap
  obtain ⟨δ, _, hδ, _, _, _, _, _⟩ := exists_cutFill_change hstand hfill hH hU hfin (V - G) hz
  let δU := δ.zeroExtend hU.1 hD hDU
  have hδV : δU.toFun =ᵐ[volume.restrict U] (W - V).toFun := by
    filter_upwards [hδ] with x hx
    change δU.toFun x = cutFill kit H U (V - G).toFun x - (V - G).toFun x at hx
    rw [H1Function.sub_toFun, hW, hx]
    change cutFill kit H U (V - G).toFun x - (V.toFun x - G.toFun x) =
      G.toFun x + cutFill kit H U (V - G).toFun x - V.toFun x
    ring
  have hδG := RoughDrift.grad_ae_eq_of_ae_eq hU.1 δU.toH1Function (W - V) hδV
  have hP' := hP hH hU.1 hUb hg hg' hgap δ
  have hL : (eLpNorm δU.toFun 2 (volume.restrict U)).toReal =
      (eLpNorm δ.toFun 2 (volume.restrict D)).toReal := by
    rw [H10Function.zeroExtend_toFun, eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet,
      Measure.restrict_restrict hD.measurableSet, inter_eq_left.mpr hDU]
  have hN : (vecLpNorm 2 U δU.grad).toReal = (vecLpNorm 2 D δ.grad).toReal := by
    rw [vecLpNorm, vecLpNorm, H10Function.zeroExtend_grad]
    have he : (fun x => vecEuclideanNorm (D.indicator δ.grad x)) =
        D.indicator (fun x => vecEuclideanNorm (δ.grad x)) := by
      funext x
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet,
      Measure.restrict_restrict hD.measurableSet, inter_eq_left.mpr hDU]
  have hvalue : (∫ x in U, (V.toFun x - W.toFun x) ^ 2) =
      ∫ x in U, δU.toFun x ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hδV] with x hx
    rw [hx, H1Function.sub_toFun]
    change _ = (W.toFun x - V.toFun x) ^ 2
    ring
  have hgval : (∫ x in U, vecNormSq (δU.grad x)) =
      ∫ x in U, vecNormSq (W.grad x - (1 : ℝ) • V.grad x) := by
    apply integral_congr_ae
    filter_upwards [hδG] with x hx
    change δU.grad x = (W - V).grad x at hx
    rw [hx, H1Function.sub_grad, one_smul]
  have hmem : MemVectorL2On U δU.grad := δU.gradMemL2
  rw [hvalue, ← toReal_eLpNorm_two_eq_sqrt_sq δU.memL2, hL]
  refine hP'.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg hB.le (uStar_nonneg hH)))
  rw [← hN, vecLpNorm, toReal_eLpNorm_two_eq_sqrt_sq hmem.memLp_vecEuclideanNorm]
  simp only [vecEuclideanNorm_sq, hgval]
  exact (sqrt_setIntegral_vecNormSq_sub_smul_le W.gradMemL2 V.gradMemL2 zero_le_one).trans_eq
    (by rw [one_mul, add_comm])

end IsotropicDrift.Foundations.ConstitutiveCore
