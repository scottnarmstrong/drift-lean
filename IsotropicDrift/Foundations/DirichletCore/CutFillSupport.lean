/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.DirichletCore.CutFillPiece
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Support of the cut-fill discrepancy

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ}
variable {H : Set (Label d)} {U : Set (Vec d)}

/-- With input zero on every exceptional piece, the cut-fill discrepancy
is supported on the union of the other pieces, as in Section 15.
Its norms on that union and on the full comparison domain are equal. -/
theorem eLpNorm_cutFill_sub_eq_of_zero_on_bad_pieces (hH : IsAdmissibleHierarchy p.S n H)
    (hU : IsFillWindow U) (hUb : Bornology.IsBounded U)
    (hAb : Bornology.IsBounded
      (⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y))
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (w : H1Function U)
    (hw : ∃ w₀ : H10Function U, w₀.toFun =ᵐ[volume.restrict U] w.toFun)
    (tw : H1Function U) (htw : tw.toFun =ᵐ[volume.restrict U] cutFill kit H U w.toFun)
    (Z : Set (Vec d))
    (hzero : ∀ x ∈ fillBalls H 3.6 ∩ U, ¬Disjoint (connectedComponentIn (fillBalls H 3.6) x) Z →
      w.toFun =ᵐ[volume.restrict (U ∩ connectedComponentIn (fillBalls H 3.6) x)] 0)
    (q : ℝ≥0∞) :
    let E := ⋃ (D : Set (Vec d)) (_ : ∃ x ∈ fillBalls H 3.6 ∩ U,
      D = connectedComponentIn (fillBalls H 3.6) x ∧ Disjoint D Z), U ∩ D
    eLpNorm (fun x => w.toFun x - tw.toFun x) q (volume.restrict U) =
      eLpNorm (fun x => w.toFun x - tw.toFun x) q (volume.restrict E) := by
  classical
  intro E
  let A := ⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y
  let I := {D : Set (Vec d) | ∃ x ∈ fillBalls H 3.6 ∩ U,
    D = connectedComponentIn (fillBalls H 3.6) x ∧ Disjoint D Z}
  let J := {D : Set (Vec d) | ∃ x ∈ fillBalls H 3.6 ∩ U,
    D = connectedComponentIn (fillBalls H 3.6) x ∧ ¬Disjoint D Z}
  have hF := finite_components_meeting (by norm_num : (0 : ℝ) < 3.6)
    (by norm_num : (3.6 : ℝ) ≤ 10) hH hUb
  have hI : I.Finite := hF.subset fun _ ⟨x, hx, he, _⟩ => ⟨x, hx, he⟩
  have hJ : J.Finite := hF.subset fun _ ⟨x, hx, he, _⟩ => ⟨x, hx, he⟩
  let : Fintype J := hJ.fintype
  let : Fintype I := hI.fintype
  have hBalls : IsOpen (fillBalls H 3.6) :=
    isOpen_biUnion fun β (_ : β ∈ H) => isOpen_eBall β.center _
  have hE : MeasurableSet E := by
    have he : E = ⋃ D : I, U ∩ (D : Set (Vec d)) := by
      exact biUnion_eq_iUnion I (fun D _ => U ∩ D)
    rw [he]
    apply MeasurableSet.iUnion
    rintro ⟨D, x, _, rfl, _⟩
    exact (hU.1.inter hBalls.connectedComponentIn).measurableSet
  have hEU : E ⊆ U := iUnion₂_subset fun _ _ => inter_subset_left
  let f := fun y => w.toFun y - tw.toFun y
  have hBad (D : J) : ∀ᵐ y ∂volume.restrict U, y ∈ U ∩ D.1 → f y = 0 := by
    obtain ⟨x, hx, he, hb⟩ := D.2
    have hNo := hzero x hx (he ▸ hb)
    have hT := (cutFill_on_piece hH hU hAb hfill hstanding w hw tw htw hx).2.2 hNo
    rw [show (D : Set (Vec d)) = connectedComponentIn (fillBalls H 3.6) x from he]
    apply ae_restrict_of_ae
    apply (ae_restrict_iff' (hU.1.inter hBalls.connectedComponentIn).measurableSet).mp
    filter_upwards [hNo, hT] with y hwy hty
    change w.toFun y - tw.toFun y = 0
    rw [hwy, hty, Pi.zero_apply, sub_self]
  have hAll := ae_all_iff.mpr hBad
  have hf : E.indicator f =ᵐ[volume.restrict U] f := by
    filter_upwards [htw, hAll, ae_restrict_mem hU.1.measurableSet] with y hy hAll hyU
    by_cases h : y ∈ E
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      symm
      by_cases hA : y ∈ A
      · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hA
        have hbad : ¬Disjoint (connectedComponentIn (fillBalls H 3.6) x) Z :=
          fun hd => h (mem_iUnion₂.mpr ⟨_, ⟨x, hx, rfl, hd⟩, hyU, hxy⟩)
        exact hAll ⟨_, x, hx, rfl, hbad⟩ ⟨hyU, hxy⟩
      · have he : cutFill kit H U w.toFun y = w.toFun y := by
          unfold cutFill
          exact ite_eq_right hA
        change w.toFun y - tw.toFun y = 0
        rw [hy, he, sub_self]
  change eLpNorm f q (volume.restrict U) = eLpNorm f q (volume.restrict E)
  rw [← eLpNorm_congr_ae hf, eLpNorm_indicator_eq_eLpNorm_restrict hE,
    Measure.restrict_restrict hE, inter_eq_left.mpr hEU]

end IsotropicDrift.Foundations.DirichletCore
