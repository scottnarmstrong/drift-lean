/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.FillGeometry
public import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.H1.Algebra

/-!
# Sobolev cut fill on the comparison window

The cut fill acts on the zero-trace discrepancy and the change it makes
has zero trace on the cut domain (Section 8
and Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)} {kit : Kit d}

/-- The supported smooth approximation in the construction interface gives
an actual `H¹₀` representative of the stated value and gradient. -/
theorem exists_h10_of_isW10pIn {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (h : IsW10pIn 2 U f Df) :
    ∃ v : H10Function U, v.toFun =ᵐ[volume.restrict U] f ∧
      v.grad =ᵐ[volume.restrict U] Df := by
  obtain ⟨v, hv, hf, hg⟩ := h
  obtain ⟨hv⟩ := hv
  have ha : v.toH1Function.SupportedSmoothApproximation := by
    change v.toH1Function.toW1pFunction.SupportedSmoothApproximation
    rw [W1pFunction.toW1pFunction_toH1Function]
    exact hv
  exact ⟨v.toH1Function.toH10Function ha, hf, hg⟩

/-- A zero-trace input restricts to the cut of any open union of fill balls
and extends by zero across the window boundary (Section 8). -/
theorem fillIIInput_restrict_h10 (hU : IsOpen U) {C : Set (Vec d)} (hC : IsOpen C)
    {I : Set (Label d)} (hI : fillBalls I 3.6 = C)
    (v : H10Function U) {w : Vec d → ℝ}
    (hw : v.toFun =ᵐ[volume.restrict U] w) :
    FillIIInput I (U ∩ C) w := by
  classical
  rw [FillIIInput, hI]
  right
  let v' := (v.zeroExtendToH1 isOpen_univ hU (subset_univ U)).restrict hC (subset_univ C)
  refine ⟨v', ?_⟩
  rw [H1Function.restrict_toFun, H10Function.zeroExtendToH1_toFun]
  have ha : ∀ᵐ x ∂volume, x ∈ U → v.toFun x = w x :=
    (ae_restrict_iff' hU.measurableSet).mp hw
  filter_upwards [ae_restrict_mem hC.measurableSet,
    ae_mono (Measure.restrict_le_self : volume.restrict C ≤ volume) ha] with x hx hwx
  by_cases hxu : x ∈ U
  · rw [indicator_of_mem hxu, indicator_of_mem (show x ∈ U ∩ C from ⟨hxu, hx⟩)]
    exact hwx hxu
  · rw [indicator_of_notMem hxu, indicator_of_notMem (fun h : x ∈ U ∩ C => hxu h.1)]

/-- If `w ∈ H¹₀(U)`, its actual cut fill differs from `w` by the zero
extension of an `H¹₀(U ∩ H(3.6))` function. The local gradient and norm
estimate are those of Proposition p.fill(ii)(a), Section 8. -/
theorem exists_cutFill_change (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S N H) (hU : IsFillWindow U)
    (hfin : (labelsInside H 3.6 (fillComponents H U)).Finite)
    (w : H1Function U) (hw : IsW10pIn 2 U w.toFun w.grad) :
    let C := fillComponents H U
    let D := U ∩ C
    let I := labelsInside H 3.6 C
    ∃ (v : H10Function D) (Dw : Vec d → Vec d),
      (v.zeroExtend hU.1 (hU.1.inter isOpen_fillComponents) inter_subset_left).toFun
        =ᵐ[volume.restrict U] (fun x => cutFill kit H U w.toFun x - w x) ∧
      v.grad =ᵐ[volume.restrict D] (fun x => Dw x - w.grad x) ∧
      VecMemLp 2 D Dw ∧
      HasWeakGradientOn D (kit.fillComp I D w.toFun) Dw ∧
      vecLpNorm 2 D Dw ≤ ENNReal.ofReal (κ.C ^ (N + 1)) *
        vecLpNorm 2 (D \ fillBalls I 3.20) w.grad ∧
      ∀ β ∈ I, ∃ c : ℝ, ∀ᵐ x ∂volume, x ∈ eBall β.center (3.20 * (cRad d * β.radius)) →
        D.indicator (kit.fillComp I D w.toFun) x = c := by
  intro C D I
  classical
  have hD : IsOpen D := hU.1.inter isOpen_fillComponents
  let wD := w.restrict hD inter_subset_left
  obtain ⟨v, hv, _⟩ := exists_h10_of_isW10pIn hw
  obtain ⟨Dw, _, hDw, hwD, hΔ, _, hnorm, hplat, _⟩ :=
    (hfill hstand N I D (fillHypII_fillComponents hH hU hfin).2).2.2.2
      wD (fillIIInput_restrict_h10 hU.1 isOpen_fillComponents
        (fillBalls_labelsInside_fillComponents hH) v hv)
  obtain ⟨δ, hδ, hgδ⟩ := exists_h10_of_isW10pIn hΔ
  refine ⟨δ, Dw, ?_, hgδ, hDw, hwD, hnorm, hplat⟩
  rw [H10Function.zeroExtend_toFun]
  have ha := (ae_restrict_iff' hD.measurableSet).mp hδ
  filter_upwards [ae_restrict_mem hU.1.measurableSet,
    ae_mono (Measure.restrict_le_self : volume.restrict U ≤ volume) ha] with x hx hdx
  by_cases hxc : x ∈ C
  · rw [indicator_of_mem (show x ∈ D from ⟨hx, hxc⟩)]
    change δ.toFun x = (if x ∈ C then kit.fillComp I D w.toFun x else w x) - w x
    rw [ite_eq_left hxc]
    exact hdx ⟨hx, hxc⟩
  · rw [indicator_of_notMem (fun h : x ∈ D => hxc h.2)]
    change 0 = (if x ∈ C then kit.fillComp I D w.toFun x else w x) - w x
    rw [ite_eq_right (fun h => (hxc h).elim), sub_self]

end IsotropicDrift.Foundations.ConstitutiveCore
