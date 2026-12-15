/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import IsotropicDrift.Foundations.RoughDrift.Defs
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.H1.Algebra
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace

/-!
# The cut fill preserves zero trace

The paper, Section 15, using the
component fill of Section 8.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
variable {U : Set (Vec d)}

/-- The finite label set of the active components satisfies the hypotheses of
the cut fill in Section 8. -/
theorem fill_window_geometry (hH : IsAdmissibleHierarchy p.S n H)
    (hAb : Bornology.IsBounded
      (⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x))
    (hU : IsFillWindow U) :
    let A := ⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x
    let I := labelsInside H 3.6 A
    fillBalls I 3.6 = A ∧ IsOpen A ∧ FillHypII p n I (U ∩ A) := by
  intro A I
  have ho : IsOpen (fillBalls H 3.6) :=
    isOpen_biUnion fun β (_ : β ∈ H) => isOpen_eBall β.center _
  have hAo : IsOpen A := isOpen_biUnion fun _ _ => ho.connectedComponentIn
  have hAint : A ⊆ fillBalls H 3.6 :=
    iUnion₂_subset fun _ _ => connectedComponentIn_subset _ _
  have hSat (x : Vec d) (hx : x ∈ A) : connectedComponentIn (fillBalls H 3.6) x ⊆ A := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    rw [← connectedComponentIn_eq hxy]
    exact fun t ht => mem_iUnion₂.mpr ⟨y, hy, ht⟩
  have hEq : fillBalls I 3.6 = A := by
    apply Subset.antisymm (iUnion₂_subset fun β hβ => hβ.2)
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp (hAint hx)
    exact mem_iUnion₂.mpr ⟨β, ⟨hβ, (ball_subset_component (by norm_num) hH hβ hxβ).trans
      (hSat x hx)⟩, hxβ⟩
  have hFinite : I.Finite := by
    apply (finite_labels_meeting_ten hH hAb).subset
    intro β hβ
    have hr := expanded_radius_pos hH hβ.1
    have hc : β.center ∈ eBall β.center (3.6 * (cRad d * β.radius)) := by
      change vecEuclideanNorm (β.center - β.center) < _
      rw [sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
      exact mul_pos (by norm_num) hr
    have hb : β.center ∈ eBall β.center (10 * (cRad d * β.radius)) :=
      (show vecEuclideanNorm (β.center - β.center) < _ from hc).trans
        (mul_lt_mul_of_pos_right (by norm_num) hr)
    exact ⟨hβ.1, β.center, hb, hβ.2 hc⟩
  refine ⟨hEq, hAo, H, hH, fun _ hβ => hβ.1, hFinite, ?_, ?_, Or.inr ⟨U, hU, ?_⟩⟩
  · rw [hEq]
    exact hSat
  · rw [hEq]
    exact fun β hβ h => ⟨hβ, h⟩
  · rw [hEq]

/-- Zero extension supplies the cut-mode input at Section 8. -/
theorem fillIIInput_of_h10 (hU : IsOpen U) {A : Set (Vec d)} (hA : IsOpen A)
    {I : Set (Label d)} (hEq : fillBalls I 3.6 = A) (w : H10Function U)
    {f : Vec d → ℝ} (hw : w.toFun =ᵐ[volume.restrict U] f) :
    FillIIInput I (U ∩ A) f := by
  right
  rw [hEq]
  let wExt := w.zeroExtendToH1 isOpen_univ hU (subset_univ U)
  refine ⟨wExt.restrict hA (subset_univ A), ?_⟩
  have hw' : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U → w.toFun x = f x :=
    (ae_restrict_iff' hU.measurableSet).mp hw
  filter_upwards [ae_restrict_mem hA.measurableSet, ae_restrict_of_ae hw'] with x hx hxw
  change U.indicator w.toFun x = (U ∩ A).indicator f x
  by_cases hu : x ∈ U
  · rw [indicator_of_mem hu, indicator_of_mem (show x ∈ U ∩ A from ⟨hu, hx⟩), hxw hu]
  · rw [indicator_of_notMem hu, indicator_of_notMem (fun h => hu h.1)]

open scoped Classical in
/-- The cut-mode fill of a zero-trace input has a zero-trace representative.
Its gradient and norm on the active pieces are as in Section 15. -/
theorem exists_h10_cutFill_with_gradient (hH : IsAdmissibleHierarchy p.S n H)
    (hU : IsFillWindow U)
    (hAb : Bornology.IsBounded
      (⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x))
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (w : H1Function U)
    (hw : ∃ w0 : H10Function U, w0.toFun =ᵐ[volume.restrict U] w.toFun) :
    let A := ⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x
    let I := labelsInside H 3.6 A
    let D := U ∩ A
    ∃ (tw : H10Function U) (DΦ : Vec d → Vec d),
      tw.toFun =ᵐ[volume.restrict U] cutFill kit H U w.toFun ∧
      (∀ᵐ x ∂volume.restrict U, tw.grad x = if x ∈ D then DΦ x else w.grad x) ∧
      VecMemLp 2 D DΦ ∧
      vecLpNorm 2 D DΦ ≤ ENNReal.ofReal (κ.C ^ (n + 1)) *
        vecLpNorm 2 (D \ fillBalls I 3.20) w.grad := by
  classical
  intro A I D
  obtain ⟨hEq, hA, hHyp⟩ := fill_window_geometry hH hAb hU
  have hDo : IsOpen D := hU.1.inter hA
  have hDU : D ⊆ U := inter_subset_left
  obtain ⟨w0, hw0⟩ := hw
  let wD := w.restrict hDo hDU
  have hDInput : FillIIInput I D wD := fillIIInput_of_h10 hU.1 hA hEq w0 hw0
  obtain ⟨DΦ, _, hDΦ, _, htrace, _, hnorm, _⟩ := (hfill hstanding n I D hHyp).2.2.2 wD hDInput
  obtain ⟨v, ⟨ha⟩, hv, hvD⟩ := htrace
  let v0 := v.toH1Function.toH10Function (show v.toH1Function.SupportedSmoothApproximation from
    by
      change v.toH1Function.toW1pFunction.SupportedSmoothApproximation
      rw [W1pFunction.toW1pFunction_toH1Function]
      exact ha)
  let ve := v0.zeroExtend hU.1 hDo hDU
  obtain ⟨vneg, hvneg⟩ := exists_h10_smul (-1) ve
  obtain ⟨tw, htw⟩ := exists_h10_sub w0 vneg
  have hwD := RoughDrift.grad_ae_eq_of_ae_eq hU.1 w0.toH1Function w hw0
  have hvD' : ∀ᵐ x ∂volume.restrict U, x ∈ D → v.grad x = DΦ x - w.grad x := by
    have he : ∀ᵐ x ∂volume.restrict D, v.grad x = DΦ x - w.grad x := hvD
    exact ae_restrict_of_ae ((ae_restrict_iff' hDo.measurableSet).mp he)
  have htwD : ∀ᵐ x ∂volume.restrict U,
      tw.grad x = if x ∈ D then DΦ x else w.grad x := by
    filter_upwards [hwD, hvD'] with x hwx hvx
    rw [htw, hvneg, H1Function.sub_grad, H1Function.smul_grad, H10Function.zeroExtend_grad]
    change w0.grad x - (-1 : ℝ) • D.indicator v.grad x =
      if x ∈ D then DΦ x else w.grad x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, ite_eq_left hx, hwx, hvx hx, neg_one_smul, sub_neg_eq_add,
        add_comm, sub_add_cancel]
    · rw [indicator_of_notMem hx, ite_eq_right hx, smul_zero, sub_zero, hwx]
  refine ⟨tw, DΦ, ?_, htwD, hDΦ, hnorm⟩
  have hv' : ∀ᵐ x ∂volume.restrict U, x ∈ D →
        v.toFun x = kit.fillComp I D w.toFun x - w.toFun x := by
    have hv₀ : ∀ᵐ x ∂volume.restrict D, v.toFun x = kit.fillComp I D w.toFun x - w.toFun x := hv
    exact ae_restrict_of_ae ((ae_restrict_iff' hDo.measurableSet).mp hv₀)
  filter_upwards [ae_restrict_mem hU.1.measurableSet, hv', hw0] with x hx hval hval0
  rw [htw, hvneg, H1Function.sub_toFun, H1Function.smul_toFun, H10Function.zeroExtend_toFun]
  simp only [neg_one_mul, sub_neg_eq_add, hval0]
  by_cases hxA : x ∈ A
  · have hxD : x ∈ D := ⟨hx, hxA⟩
    rw [indicator_of_mem hxD]
    change w.toFun x + v.toFun x = _
    rw [hval hxD, cutFill, ite_eq_left hxA]
    change w.toFun x + (kit.fillComp I D w.toFun x - w.toFun x) = kit.fillComp I D w.toFun x
    rw [add_comm, sub_add_cancel]
  · rw [indicator_of_notMem (fun h : x ∈ D => hxA h.2)]
    rw [add_zero, cutFill]
    change w.toFun x = if x ∈ A then kit.fillComp I D w.toFun x else w.toFun x
    rw [ite_eq_right hxA]

/-- The cut-mode fill of a zero-trace input has a zero-trace representative.
The active components are bounded by the enclosure at Section 15. -/
theorem exists_h10_cutFill (hH : IsAdmissibleHierarchy p.S n H)
    (hU : IsFillWindow U)
    (hAb : Bornology.IsBounded
      (⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x))
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (w : H1Function U)
    (hw : ∃ w0 : H10Function U, w0.toFun =ᵐ[volume.restrict U] w.toFun) :
    ∃ tw : H10Function U, tw.toFun =ᵐ[volume.restrict U] cutFill kit H U w.toFun := by
  obtain ⟨tw, _, ht, _, _, _⟩ := exists_h10_cutFill_with_gradient hH hU hAb hfill hstanding w hw
  exact ⟨tw, ht⟩

private theorem bounded_active_fill (hH : IsAdmissibleHierarchy p.S n H)
    (hUb : Bornology.IsBounded U) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius)) :
    Bornology.IsBounded (⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x) := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall (0 : Vec d)
  apply (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := R + 8 * uStar H U)).subset
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
  have hxC := mem_connectedComponentIn hx.1
  have h := diameter_component_fill_le hH hg hg' hgap hx.1 ⟨x, hxC, hx.2⟩ y hyx x hxC
  have hdist : dist y x ≤ 8 * uStar H U := by
    rw [dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans h
  exact Metric.mem_closedBall.mpr ((dist_triangle y x 0).trans
    (by linarith only [hdist, Metric.mem_closedBall.mp (hR hx.2)]))

/-- The flattened solution and the constant-coefficient solution have the same
trace, as used by the duality test at Section 15. -/
theorem sameTrace_of_cutFill (hH : IsAdmissibleHierarchy p.S n H)
    (hU : IsFillWindow U) (hUb : Bornology.IsBounded U) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius))
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) {V G Vflat wG : H1Function U}
    (hVG : SameTrace V G) (hwG : SameTrace wG G)
    (hVflat : Vflat.toFun = fun x => G.toFun x + cutFill kit H U (fun y => V.toFun y - G.toFun y) x) :
    SameTrace Vflat wG := by
  obtain ⟨w0, hw0, _⟩ := hVG
  obtain ⟨wG0, hwG0, _⟩ := hwG
  obtain ⟨tw, htw⟩ := exists_h10_cutFill hH hU (bounded_active_fill hH hUb hg hg' hgap)
    hfill hstanding (V - G) ⟨w0, hw0.mono fun _ hx => hx.symm⟩
  obtain ⟨v, hv⟩ := exists_h10_sub tw wG0
  have hval : (Vflat - wG).toFun =ᵐ[volume.restrict U] v.toFun := by
    filter_upwards [htw, hwG0] with x htwx hwGx
    change Vflat.toFun x - wG.toFun x = v.toH1Function.toFun x
    rw [hv, H1Function.sub_toFun]
    change Vflat.toFun x - wG.toFun x = tw.toFun x - wG0.toFun x
    rw [← hwGx, htwx, hVflat]
    change G.toFun x + cutFill kit H U _ x - wG.toFun x =
      cutFill kit H U _ x - (wG.toFun x - G.toFun x)
    rw [sub_sub_eq_add_sub, add_comm (G.toFun x), H1Function.sub_toFun]
  exact ⟨v, hval, RoughDrift.grad_ae_eq_of_ae_eq hU.1 (Vflat - wG) v.toH1Function hval⟩

end IsotropicDrift.Foundations.DirichletCore
