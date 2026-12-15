/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CutFill
public import PDEFoundation.Sobolev.H1.Algebra
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace

/-!
# Localization of the cut-fill gradient

The componentwise clause of p.fill(ii) permits the gradient estimate
on each cut piece with the data on that piece
(Section 8 and Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)} {kit : Kit d}

private theorem eq_component_inside {A B : Set (Vec d)} (hAB : A ⊆ B) {x : Vec d}
    (hx : x ∈ B) (hC : connectedComponentIn B x ⊆ A) :
    connectedComponentIn A x = connectedComponentIn B x :=
  Subset.antisymm (connectedComponentIn_mono x hAB)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) hC)

/-- In a cut piece, the filled gradient is the datum gradient plus the
gradient of the same component's scalar fill (Section 11). -/
theorem exists_cut_component_gradient (hstand : κ.Standing p)
    (hfill : FillIISpec κ p kit.fillComp) (hH : IsAdmissibleHierarchy p.S N H)
    (hU : IsFillWindow U)
    (hfin : (labelsInside H 3.6 (fillComponents H U)).Finite)
    (G V W : H1Function U) (hw : IsW10pIn 2 U (V - G).toFun (V - G).grad)
    (hW : W.toFun = fun x => G x + cutFill kit H U (fun y => V y - G y) x)
    {x : Vec d} (hx : x ∈ U ∩ fillBalls H 3.6) :
    let C := connectedComponentIn (fillBalls H 3.6) x
    let D := U ∩ C
    ∃ DV : Vec d → Vec d, VecMemLp 2 D DV ∧
      W.grad =ᵐ[volume.restrict D] (fun y => G.grad y + DV y) ∧
      vecLpNorm 2 D DV ≤ ENNReal.ofReal (κ.C ^ (N + 1)) *
        vecLpNorm 2 (D \ fillBalls H 3.20) (V - G).grad := by
  intro C D
  classical
  let A := fillComponents H U
  let D₀ := U ∩ A
  let I₀ := labelsInside H 3.6 A
  let I := labelsInside H 3.6 C
  let w := V - G
  have hCA : C ⊆ A := fun y hy => mem_iUnion₂.mpr ⟨x, ⟨hx.2, hx.1⟩, hy⟩
  have hDD : D ⊆ D₀ := inter_subset_inter_right _ hCA
  have hI : I ⊆ I₀ := fun _ hb => ⟨hb.1, hb.2.trans hCA⟩
  have hfin' : I.Finite := hfin.subset hI
  have hA : fillBalls I₀ 3.6 = A := fillBalls_labelsInside_fillComponents hH
  have hC : fillBalls I 3.6 = C := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨β, hβ, hyb⟩ := mem_iUnion₂.mp hy
      exact hβ.2 hyb
    · intro y hy
      obtain ⟨β, hβ, hyb⟩ := mem_iUnion₂.mp (connectedComponentIn_subset _ _ hy)
      exact mem_iUnion₂.mpr ⟨β, ⟨hβ,
        (ball_subset_component (by norm_num) hH hβ hyb).trans (connectedComponentIn_eq hy).symm.le⟩, hyb⟩
  have hD₀ : IsOpen D₀ := hU.1.inter isOpen_fillComponents
  have hCo : IsOpen C := (isOpen_biUnion fun β (_ : β ∈ H) =>
    isOpen_eBall β.center (3.6 * (cRad d * β.radius))).connectedComponentIn
  have hD : IsOpen D := hU.1.inter hCo
  have hFill : FillHypII p N I D := by
    refine ⟨H, hH, fun _ hβ => hβ.1, hfin', ?_, ?_, Or.inr ⟨U, hU, ?_⟩⟩
    · rw [hC]
      intro y hy
      exact (connectedComponentIn_eq hy).symm.le
    · rw [hC]
      exact fun β hβ hb => ⟨hβ, hb⟩
    · rw [hC]
  obtain ⟨w₀, hw₀, _⟩ := exists_h10_of_isW10pIn hw
  let wD₀ := w.restrict hD₀ inter_subset_left
  let wD := w.restrict hD inter_subset_left
  have hin₀ : FillIIInput I₀ D₀ wD₀.toFun :=
    fillIIInput_restrict_h10 hU.1 isOpen_fillComponents hA w₀ hw₀
  have hin : FillIIInput I D wD.toFun := fillIIInput_restrict_h10 hU.1 hCo hC w₀ hw₀
  obtain ⟨DV, hm, hDw, hg, _, _, hnorm, _⟩ := (hfill hstand N I D hFill).2.2.2 wD hin
  have hS : fillBalls I₀ 3.6 ⊆ fillBalls H 3.6 := by
    intro y hy
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨β, hβ.1, hyβ⟩
  have he : connectedComponentIn (fillBalls I₀ 3.6) x = C :=
    eq_component_inside hS hx.2 (hA.symm ▸ hCA)
  have hx₀ : x ∈ fillBalls I₀ 3.6 := hA.symm ▸ hCA (mem_connectedComponentIn hx.2)
  have hrel := (hfill hstand N I₀ D₀ (fillHypII_fillComponents hH hU hfin).2).2.2.1 x hx₀
    wD₀ wD₀ hin₀ hin₀ EventuallyEq.rfl
  have hID : labelsInside I₀ 3.6 C = I := by
    ext β
    exact ⟨fun hβ => ⟨hβ.1.1, hβ.2⟩, fun hβ => ⟨hI hβ, hβ.2⟩⟩
  have hDC : C ∩ D₀ = D := by
    ext y
    exact ⟨fun hh => ⟨hh.2.1, hh.1⟩, fun hh => ⟨hh.2, hh.1, hCA hh.2⟩⟩
  change kit.fillComp I₀ D₀ wD₀.toFun =ᵐ[volume.restrict
    (connectedComponentIn (fillBalls I₀ 3.6) x ∩ D₀)]
      kit.fillComp (labelsInside I₀ 3.6 (connectedComponentIn (fillBalls I₀ 3.6) x))
        (connectedComponentIn (fillBalls I₀ 3.6) x ∩ D₀) wD₀.toFun at hrel
  rw [he, hDC, hID] at hrel
  let vD : H1Function D := ⟨kit.fillComp I D wD.toFun, DV, hm, hDw, hg⟩
  have hgrad : W.grad =ᵐ[volume.restrict D] (fun y => G.grad y + DV y) := by
    have hvalue : (W.restrict hD inter_subset_left).toFun =ᵐ[volume.restrict D]
        ((G.restrict hD inter_subset_left) + vD).toFun := by
      filter_upwards [hrel, ae_restrict_mem hD.measurableSet] with y hy hyD
      rw [H1Function.restrict_toFun, hW, H1Function.add_toFun, H1Function.restrict_toFun]
      have hcut : cutFill kit H U (fun y => V y - G y) y = kit.fillComp I₀ D₀ wD₀.toFun y := by
        change (if y ∈ A then kit.fillComp I₀ D₀ wD₀.toFun y else w y) = _
        exact ite_eq_left (hCA hyD.2)
      simp only [hcut, vD, wD, wD₀, H1Function.restrict_toFun]
      have heval : wD₀.toFun = w.toFun := H1Function.restrict_toFun w hD₀ inter_subset_left
      rw [heval] at hy
      exact congrArg (fun r => G y + r) hy
    simpa only [H1Function.restrict_grad, H1Function.add_grad] using
      RoughDrift.grad_ae_eq_of_ae_eq hD _ _ hvalue
  refine ⟨DV, hDw, hgrad, ?_⟩
  refine hnorm.trans (mul_le_mul_right ?_ _)
  apply eLpNorm_mono_measure
  apply Measure.restrict_mono_set
  intro y hy
  refine ⟨hy.1, fun hh => hy.2 ?_⟩
  obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hh
  have hyB : y ∈ eBall β.center (3.6 * (cRad d * β.radius)) :=
    (show vecEuclideanNorm (y - β.center) < 3.20 * (cRad d * β.radius) from hyβ).trans
      (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))
  exact mem_iUnion₂.mpr ⟨β, ⟨hβ,
    (ball_subset_component (by norm_num) hH hβ hyB).trans (connectedComponentIn_eq hy.1.2).symm.le⟩, hyβ⟩

end IsotropicDrift.Foundations.ConstitutiveCore
