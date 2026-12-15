/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CutGradientBound
import IsotropicDrift.Foundations.ConstitutiveCore.PiecePoincare
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Measure.EuclideanFieldLpTriangle
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# The source test modulus

Split the zero-trace test into its fill and the componentwise
discrepancy, and use the cube length for one and the component
diameter for the other (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

/-- The Poincaré inequality for the source test in Section 11 before inserting
the dual minimizer energy. In particular the full test gradient only
occurs with the length `u_*`. -/
theorem exists_filled_poincare (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ : KitConstants d} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)} {kit : Kit d},
      κ.Standing p → FillIISpec κ p kit.fillComp → IsAdmissibleHierarchy p.S N H →
      ∀ {g : ℝ}, 0 ≤ g → g ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ g * (cRad d * γ.radius)) →
      ∀ (c : Vec d) {l : ℝ}, 0 < l →
      let Q := cube c l
      ∀ w : H10Function Q,
        (eLpNorm w.toFun 2 (volume.restrict Q)).toReal ≤
          C * ((l + uStar H Q) * (κ.C ^ (N + 1) + 1) *
            (vecLpNorm 2 (Q \ fillBalls H 3.20) w.grad).toReal +
            uStar H Q * (vecLpNorm 2 Q w.grad).toReal) := by
  obtain ⟨P, hP, hp⟩ := PoincareForms.exists_poincare_h10 d hd
  obtain ⟨B, hB, hb⟩ := exists_poincare_cutComponents hd
  let C := max (P * Real.sqrt d) B
  refine ⟨C, hB.trans_le (le_max_right _ _), ?_⟩
  intro κ p N H kit hstand hfill hH g hg hg' hgap c l hl Q w
  classical
  let D := Q ∩ fillComponents H Q
  let K := fillBalls H 3.20
  have hQo : IsOpen Q := PoincareForms.isOpen_cube c l
  have hQb := (PoincareForms.isOpenBoundedConvexDomain_cube c l).isBoundedDomain.isBounded
  have hwin : IsFillWindow Q := ⟨hQo, Or.inl ⟨c, l, hl, rfl⟩⟩
  have hfin := finite_labelsInside_fillComponents hH hQb hg hg' hgap
  obtain ⟨W, hW, hWg⟩ := exists_cutFill_h10_grad_bound hstand hfill hH hwin hfin w
  obtain ⟨δ, _, hδ, _, _, _, _, _⟩ := exists_cutFill_change hstand hfill hH hwin hfin
    w.toH1Function ⟨w.toH1Function.toW1pFunction, w.hasSupportedSmoothApproximation,
      EventuallyEq.rfl, EventuallyEq.rfl⟩
  have hD : IsOpen D := hQo.inter isOpen_fillComponents
  have hDQ : D ⊆ Q := inter_subset_left
  let δQ := δ.zeroExtend hQo hD hDQ
  have hval : W.toFun =ᵐ[volume.restrict Q] (w.toH1Function + δQ.toH1Function).toFun := by
    filter_upwards [hW, hδ] with x hx hx'
    change δQ.toFun x = cutFill kit H Q w.toFun x - w x at hx'
    simp only [H1Function.add_toFun, hx, hx']
    abel
  have hgrad := RoughDrift.grad_ae_eq_of_ae_eq hQo W.toH1Function
    (w.toH1Function + δQ.toH1Function) hval
  have hu := uStar_nonneg (U := Q) hH
  let na (w : H10Function Q) := (eLpNorm w.toFun 2 (volume.restrict Q)).toReal
  let ng (w : H10Function Q) := (vecLpNorm 2 Q w.grad).toReal
  let r := (κ.C ^ (N + 1) + 1) * (vecLpNorm 2 (Q \ K) w.grad).toReal
  have hPW : na W ≤ (P * Real.sqrt d) * l * ng W := by
    have h := hp Q hQo _ (PoincareForms.hasEuclideanDiameterLE_cube c hl) W
    have hnn : 0 ≤ P * (Real.sqrt d * l) :=
      mul_nonneg hP.le (mul_nonneg (Real.sqrt_nonneg _) hl.le)
    have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := P * (Real.sqrt d * l)))
      ((show MemVectorL2On Q W.grad from W.gradMemL2).memLp_vecEuclideanNorm.eLpNorm_ne_top)
    have hreal := ENNReal.toReal_mono hf h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, ← mul_assoc P] at hreal
    exact hreal
  have hδV : (eLpNorm δQ.toFun 2 (volume.restrict Q)).toReal =
      (eLpNorm δ.toFun 2 (volume.restrict D)).toReal := by
    rw [H10Function.zeroExtend_toFun, eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet,
      Measure.restrict_restrict hD.measurableSet, inter_eq_left.mpr hDQ]
  have hδG : (vecLpNorm 2 Q δQ.grad).toReal = (vecLpNorm 2 D δ.grad).toReal := by
    rw [vecLpNorm, vecLpNorm, H10Function.zeroExtend_grad]
    have he : (fun x => vecEuclideanNorm (D.indicator δ.grad x)) =
        D.indicator (fun x => vecEuclideanNorm (δ.grad x)) := by
      funext x
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet,
      Measure.restrict_restrict hD.measurableSet, inter_eq_left.mpr hDQ]
  have hPg : ng δQ ≤ ng W + ng w := by
    have hδgr : δQ.grad =ᵐ[volume.restrict Q] fun x => W.grad x + -w.grad x := by
      filter_upwards [hgrad] with x hx
      change W.grad x = (w.toH1Function + δQ.toH1Function).grad x at hx
      simp only [H1Function.add_grad] at hx
      rw [hx]
      abel
    have hmW : MemVectorL2On Q W.grad := W.gradMemL2
    have hmw : MemVectorL2On Q w.grad := w.gradMemL2
    have hmn : MemVectorL2On Q (fun x => -w.grad x) := fun i => (hmw i).neg
    have hmd : MemVectorL2On Q (fun x => W.grad x + -w.grad x) :=
      fun i => (hmW i).add (hmn i)
    have h := eLpNorm_vecEuclideanNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      W.grad (fun x => -w.grad x) hmW.memLp_vecEuclideanNorm.aestronglyMeasurable
      hmn.memLp_vecEuclideanNorm.aestronglyMeasurable hmd.memLp_vecEuclideanNorm.aestronglyMeasurable
    simp only [vecEuclideanNorm_neg] at h
    have htopW := hmW.memLp_vecEuclideanNorm.eLpNorm_ne_top
    have htopw := hmw.memLp_vecEuclideanNorm.eLpNorm_ne_top
    have he : vecLpNorm 2 Q δQ.grad =
        eLpNorm (fun x => vecEuclideanNorm (W.grad x + -w.grad x)) 2 (volume.restrict Q) :=
      eLpNorm_congr_ae (hδgr.mono fun _ hx => congrArg vecEuclideanNorm hx)
    change (vecLpNorm 2 Q δQ.grad).toReal ≤ _
    rw [he]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htopW, htopw⟩) h).trans_eq
      (ENNReal.toReal_add htopW htopw)
  have hPv : na w ≤ na W + na δQ := by
    have h' : w.toFun =ᵐ[volume.restrict Q] fun x => W x - δQ x := by
      filter_upwards [hval] with x hx
      simp only [H1Function.add_toFun] at hx
      rw [hx, add_sub_cancel_right]
    have hnorm := eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (f := W.toFun) (g := δQ.toFun) (μ := volume.restrict Q)
    change (eLpNorm w.toFun 2 (volume.restrict Q)).toReal ≤ _
    rw [eLpNorm_congr_ae h']
    have ht := ENNReal.add_ne_top.mpr ⟨W.memL2.eLpNorm_ne_top, δQ.memL2.eLpNorm_ne_top⟩
    exact (ENNReal.toReal_mono ht hnorm).trans_eq
      (ENNReal.toReal_add W.memL2.eLpNorm_ne_top δQ.memL2.eLpNorm_ne_top)
  have hcomp : na δQ ≤ B * uStar H Q * ng δQ := by
    change (eLpNorm δQ.toFun 2 (volume.restrict Q)).toReal ≤
      B * uStar H Q * (vecLpNorm 2 Q δQ.grad).toReal
    rw [hδV, hδG]
    exact hb hH hQo hQb hg hg' hgap δ
  have hW' : ng W ≤ r := hWg
  calc
    _ ≤ na W + na δQ := hPv
    _ ≤ (P * Real.sqrt d) * l * ng W + B * uStar H Q * (ng W + ng w) :=
      add_le_add hPW (hcomp.trans (mul_le_mul_of_nonneg_left hPg (mul_nonneg hB.le hu)))
    _ ≤ C * l * r + C * uStar H Q * (r + ng w) := by
      have hC : 0 ≤ C := hB.le.trans (le_max_right _ _)
      have h₁ := mul_le_mul_of_nonneg_right (le_max_left (P * Real.sqrt d) B) hl.le
      have h₂ := mul_le_mul_of_nonneg_right (le_max_right (P * Real.sqrt d) B) hu
      exact add_le_add
        (mul_le_mul h₁ hW' ENNReal.toReal_nonneg (mul_nonneg hC hl.le))
        (mul_le_mul h₂ (add_le_add_left hW' _) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (mul_nonneg hC hu))
    _ = _ := by dsimp only [r, ng]; ring

end IsotropicDrift.Foundations.ConstitutiveCore
