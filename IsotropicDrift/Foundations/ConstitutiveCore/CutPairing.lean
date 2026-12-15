/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.FilledSolution
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentTrace
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace

/-!
# Pairing of the cut-fill correction against the test current

The cut-fill discrepancy has zero trace on every chosen collection of
pieces inside the comparison cube (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)} {kit : Kit d}

private theorem component_piece_subset {x : Vec d}
    (hx : x ∈ U ∩ fillComponents H U) :
    U ∩ connectedComponentIn (fillBalls H 3.6) x ⊆ U ∩ fillComponents H U := by
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx.2
  rw [← connectedComponentIn_eq hxz]
  exact inter_subset_inter_right _ (fun y hy => mem_iUnion₂.mpr ⟨z, hz, hy⟩)

private theorem isOpen_of_piece_saturated (hU : IsOpen U) {A : Set (Vec d)}
    (hsub : A ⊆ U ∩ fillComponents H U)
    (hSat : ∀ x ∈ A, U ∩ connectedComponentIn (fillBalls H 3.6) x ⊆ A) :
    IsOpen A := by
  have hS : IsOpen (fillBalls H 3.6) := isOpen_biUnion fun β _ => isOpen_eBall _ _
  have he : A = ⋃ x ∈ A, U ∩ connectedComponentIn (fillBalls H 3.6) x := by
    refine Subset.antisymm ?_ (iUnion₂_subset hSat)
    intro x hx
    have hu := hsub hx
    rw [inter_fillComponents] at hu
    exact mem_iUnion₂.mpr ⟨x, hx, hu.1, mem_connectedComponentIn hu.2⟩
  rw [he]
  exact isOpen_biUnion fun _ _ => hU.inter hS.connectedComponentIn

/-- Pairing against a current annihilating zero-trace gradients is unchanged
by the cut fill on any measurable region containing each cut piece it
meets (Section 11). -/
theorem setIntegral_cutFill_change_eq_zero
    (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S N H) (hU : IsFillWindow U)
    (hfin : (labelsInside H 3.6 (fillComponents H U)).Finite)
    (G V W : H1Function U) (hw : IsW10pIn 2 U (V - G).toFun (V - G).grad)
    (hW : W.toFun = fun x => G x + cutFill kit H U (fun y => V y - G y) x)
    {E Q : Set (Vec d)} (hE : MeasurableSet E) (hEU : E ⊆ U)
    (hQ : IsOpen Q) (hEQ : E ⊆ Q)
    (hSat : ∀ x ∈ E, x ∈ fillBalls H 3.6 →
      U ∩ connectedComponentIn (fillBalls H 3.6) x ⊆ E)
    {J : Vec d → Vec d} (hJ : ∀ φ : H10Function Q, ∫ x in Q, vecDot (J x) (φ.grad x) = 0) :
    ∫ x in E, vecDot (J x) (W.grad x - V.grad x) = 0 := by
  classical
  let D := U ∩ fillComponents H U
  let A := D ∩ E
  have hD : IsOpen D := hU.1.inter isOpen_fillComponents
  have hDU : D ⊆ U := inter_subset_left
  obtain ⟨δ, _, hδ, _, _, _, _, _⟩ := exists_cutFill_change hstand hfill hH hU hfin (V - G) hw
  let δU := δ.zeroExtend hU.1 hD hDU
  have hWδ : W.toFun =ᵐ[volume.restrict U] (V + δU.toH1Function).toFun := by
    filter_upwards [hδ] with x hx
    change δU.toFun x = cutFill kit H U (V - G).toFun x - (V - G) x at hx
    simp only [hW, H1Function.add_toFun, H1Function.sub_toFun, hx]
    abel
  have hg := RoughDrift.grad_ae_eq_of_ae_eq hU.1 W (V + δU.toH1Function) hWδ
  have ha : IsOpen A := by
    apply isOpen_of_piece_saturated hU.1 inter_subset_left
    intro x hx
    have h := hx.1
    rw [inter_fillComponents] at h
    intro y hy
    exact ⟨component_piece_subset hx.1 hy, hSat x hx.2 h.2 hy⟩
  have hcomp : IsOpen (D \ A) := by
    apply isOpen_of_piece_saturated hU.1 sdiff_subset
    intro x hx y hy
    refine ⟨component_piece_subset hx.1 hy, ?_⟩
    intro hyA
    have h : y ∈ U ∩ fillComponents H U := hyA.1
    rw [inter_fillComponents] at h
    have he := connectedComponentIn_eq hy.2
    have hxe := hSat y hyA.2 h.2 ⟨hx.1.1, he ▸ (mem_connectedComponentIn
      (show x ∈ fillBalls H 3.6 from (inter_fillComponents (H := H) (U := U) ▸ hx.1).2))⟩
    exact hx.2 ⟨hx.1, hxe⟩
  obtain ⟨δA, _, hgA⟩ := exists_h10_restrict_of_isOpen_sdiff ha inter_subset_left hcomp δ
  let δQ := δA.zeroExtend hQ ha (inter_subset_right.trans hEQ)
  have hge : (fun x => W.grad x - V.grad x) =ᵐ[volume.restrict E] A.indicator δA.grad := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hEU) hg, ae_restrict_mem hE] with x hx hxE
    simp only [H1Function.add_grad] at hx
    rw [hx, add_sub_cancel_left, H10Function.zeroExtend_grad]
    by_cases hxD : x ∈ D
    · rw [indicator_of_mem hxD, indicator_of_mem (show x ∈ A from ⟨hxD, hxE⟩), hgA]
    · rw [indicator_of_notMem hxD, indicator_of_notMem (fun h : x ∈ A => hxD h.1)]
  have hAE : A ⊆ E := inter_subset_right
  have hInd : (fun x => vecDot (J x) (A.indicator δA.grad x)) =
      A.indicator (fun x => vecDot (J x) (δA.grad x)) := by
    funext x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hj := hJ δQ
  rw [H10Function.zeroExtend_grad, hInd, integral_indicator ha.measurableSet,
    Measure.restrict_restrict ha.measurableSet, inter_eq_left.mpr (hAE.trans hEQ)] at hj
  rw [integral_congr_ae (hge.mono fun _ hx => congrArg (vecDot (J _)) hx), hInd,
    integral_indicator ha.measurableSet, Measure.restrict_restrict ha.measurableSet,
    inter_eq_left.mpr hAE]
  exact hj

end IsotropicDrift.Foundations.ConstitutiveCore
