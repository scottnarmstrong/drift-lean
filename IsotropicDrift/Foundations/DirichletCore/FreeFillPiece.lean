/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.Basic
import IsotropicDrift.Foundations.DirichletCore.CutFillTrace
import IsotropicDrift.Foundations.DirichletCore.FillComponentGeometry
import IsotropicDrift.Foundations.DirichletCore.FillValueBounds
import IsotropicDrift.Foundations.Gluing.RelativeZeroTrace
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Range of the lifted boundary datum on a whole component

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ}
variable {H : Set (Label d)}

/-- The fixed free fill has the range of the reflected datum on the whole
component containing the piece. The input values are compared almost
everywhere on that complete component. -/
theorem freeFill_ae_between_on_piece [Nonempty (Fin d)]
    (hH : IsAdmissibleHierarchy p.S n H)
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (z : Vec d) {R : ℝ} (hR : 0 < R)
    (g : Vec d → ℝ) (gref : H1Function (cube z (3 * R)))
    (href : EqOn gref.toFun (g ∘ foldCube z R) (cube z (3 * R)))
    (hlocal : (⋃ y ∈ fillBalls H 3.6 ∩ cube z R, connectedComponentIn (fillBalls H 3.6) y) ⊆
      cube z (3 * R))
    {x : Vec d} (hx : x ∈ fillBalls H 3.6 ∩ cube z R) {a b : ℝ} :
    let C := connectedComponentIn (fillBalls H 3.6) x
    (∀ᵐ y ∂volume.restrict C, a ≤ gref.toFun y ∧ gref.toFun y ≤ b) →
      ∀ᵐ y ∂volume.restrict (cube z R ∩ C),
        a ≤ freeFill kit H z R g y ∧ freeFill kit H z R g y ≤ b := by
  intro C hval
  let U := cube z R
  let A := ⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y
  let J := labelsInside H 3.6 A
  let I := labelsInside H 3.6 C
  have hU : IsFillWindow U := ⟨PoincareForms.isOpen_cube z R, Or.inl ⟨z, R, hR, rfl⟩⟩
  have hAb := (PoincareForms.isOpenBoundedConvexDomain_cube z (3 * R)).isBoundedDomain.isBounded.subset hlocal
  obtain ⟨hAJ, hA, hHypD⟩ := fill_window_geometry hH hAb hU
  obtain ⟨hCA, hCAeq, hJ⟩ := active_fill_labels_on_component hx
  obtain ⟨hCI, hC, hHypP⟩ := fill_component_geometry (x := x) hH hU (hAb.subset hCA)
  have hWhole {S : Set (Label d)} {D : Set (Vec d)}
      (h : FillHypII p n S D) {V : Set (Vec d)} (he : V = fillBalls S 3.6) :
      FillHypII p n S V := by
    obtain ⟨H₀, hH₀, hs, hf, ha, hb, _⟩ := h
    exact ⟨H₀, hH₀, hs, hf, ha, hb, Or.inl he⟩
  have hHypA : FillHypII p n J A := hWhole hHypD hAJ.symm
  have hHypC : FillHypII p n I C := hWhole hHypP hCI.symm
  let gr := g ∘ foldCube z R
  let refA := gref.restrict hA hlocal
  have heA : refA.toFun =ᵐ[volume.restrict A] gr := (ae_restrict_mem hA.measurableSet).mono
    fun y hy => href (hlocal hy)
  let wA : H1Function A :=
    ⟨gr, refA.grad, refA.memL2.ae_eq heA, refA.gradMemL2,
      Gluing.hasWeakGradientOn_congr refA.hasWeakGradient heA Filter.EventuallyEq.rfl⟩
  let wC := wA.restrict hC hCA
  have hxJ : x ∈ fillBalls J 3.6 := (show fillBalls J 3.6 = A from hAJ) ▸
    hCA (mem_connectedComponentIn hx.1)
  have hcomp := (hfill hstanding n J A hHypA).2.2.1 x hxJ wA wA
    (Or.inl hAJ.symm) (Or.inl hAJ.symm) Filter.EventuallyEq.rfl
  change _ =ᵐ[volume.restrict (connectedComponentIn (fillBalls J 3.6) x ∩ A)] _ at hcomp
  rw [hAJ, hCAeq, hJ, show connectedComponentIn (fillBalls H 3.6) x ∩ A = C from
    inter_eq_left.mpr hCA] at hcomp
  have hcin : ∀ᵐ y ∂volume.restrict C, a ≤ wC.toFun y ∧ wC.toFun y ≤ b := by
    filter_upwards [hval, ae_restrict_mem hC.measurableSet] with y hy hyC
    change a ≤ gr y ∧ gr y ≤ b
    have he : gref.toFun y = gr y := href (hlocal (hCA hyC))
    rw [← he]
    exact hy
  have hB := fillComp_ae_between_of_whole hHypC hCI.symm
    ⟨x, mem_connectedComponentIn hx.1⟩ hfill hstanding wC hcin
  have hfin : ∀ᵐ y ∂volume.restrict C,
      a ≤ kit.fillComp J A gr y ∧ kit.fillComp J A gr y ≤ b := by
    filter_upwards [hB, hcomp] with y hy he
    change kit.fillComp J A gr y = kit.fillComp I C gr y at he
    rw [he]
    exact hy
  filter_upwards [ae_mono (Measure.restrict_mono_set volume (inter_subset_right (s := U) (t := C))) hfin,
    ae_restrict_mem (hU.1.inter hC).measurableSet] with y hy hyUC
  change y ∈ U ∩ C at hyUC
  have he : freeFill kit H z R g y = kit.fillComp J A gr y := by
    rw [freeFill, ite_eq_left (hCA hyUC.2)]
    rfl
  rwa [he]

end IsotropicDrift.Foundations.DirichletCore
