/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.DirichletCore.CutFillTrace
import IsotropicDrift.Foundations.DirichletCore.FillComponentGeometry
import IsotropicDrift.Foundations.DirichletCore.FillValueBounds

/-!
# Range of the cut fill on one piece

The paper, Section 15 (Proposition p.fill(ii)(d) on a piece).
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction
open IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Foundations.DirichletDual

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ}
variable {H : Set (Label d)} {U : Set (Vec d)}

/-- A zero-trace datum bounded by `M` has a cut fill bounded by `M` on each piece
(the maximum principle of the fill, p.fill(ii)(d)). -/
theorem cutFill_abs_le_on_piece [Nonempty (Fin d)] (hH : IsAdmissibleHierarchy p.S n H)
    (hU : IsFillWindow U)
    (hAb : Bornology.IsBounded
      (⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y))
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (w : H1Function U)
    (hw : ∃ w₀ : H10Function U, w₀.toFun =ᵐ[volume.restrict U] w.toFun)
    {M : ℝ} (hM : 0 ≤ M) (hval : ∀ᵐ x ∂volume.restrict U, |w.toFun x| ≤ M)
    {x : Vec d} (hx : x ∈ fillBalls H 3.6 ∩ U) :
    ∀ᵐ y ∂volume.restrict (U ∩ connectedComponentIn (fillBalls H 3.6) x),
      |cutFill kit H U w.toFun y| ≤ M := by
  classical
  let A := ⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y
  let C := connectedComponentIn (fillBalls H 3.6) x
  let I := labelsInside H 3.6 C
  let P := U ∩ C
  let J := labelsInside H 3.6 A
  let D := U ∩ A
  obtain ⟨w₀, hw₀⟩ := hw
  obtain ⟨hAJ, hA, hD⟩ := fill_window_geometry hH hAb hU
  obtain ⟨hCA, hCAeq, hJ⟩ := active_fill_labels_on_component hx
  obtain ⟨hCI, hC, hP⟩ := fill_component_geometry (x := x) hH hU (hAb.subset hCA)
  have hDo : IsOpen D := hU.1.inter hA
  have hPo : IsOpen P := hU.1.inter hC
  have hPU : P ⊆ U := inter_subset_left
  let wD := w.restrict hDo inter_subset_left
  let wP := w.restrict hPo hPU
  have hwD : FillIIInput J D wD := fillIIInput_of_h10 hU.1 hA hAJ w₀ hw₀
  have hwP : FillIIInput I P wP := fillIIInput_of_h10 hU.1 hC hCI w₀ hw₀
  have hxJ : x ∈ fillBalls J 3.6 := (show fillBalls J 3.6 = A from hAJ) ▸
    hCA (mem_connectedComponentIn hx.1)
  have hcomp := (hfill hstanding n J D hD).2.2.1 x hxJ wD wD hwD hwD Filter.EventuallyEq.rfl
  change _ =ᵐ[volume.restrict (connectedComponentIn (fillBalls J 3.6) x ∩ D)] _ at hcomp
  rw [hAJ, hCAeq, hJ, show C ∩ D = P from by
    ext y
    exact ⟨fun hy => ⟨hy.2.1, hy.1⟩, fun hy => ⟨hy.2, hy.1, hCA hy.2⟩⟩] at hcomp
  have hval' : ∀ᵐ y ∂volume.restrict P, |wP.toFun y| ≤ M :=
    ae_mono (Measure.restrict_mono_set volume hPU) hval
  have hmem : x ∈ P := ⟨hx.2, mem_connectedComponentIn hx.1⟩
  have hbound := fillComp_ae_abs_le hP ⟨x, hmem⟩ hfill hstanding wP hwP hM hval'
  filter_upwards [hbound, ae_restrict_mem hPo.measurableSet, hcomp] with y hy hyP hc
  have hCy : y ∈ connectedComponentIn (fillBalls H 3.6) x := hyP.2
  have hcut : cutFill kit H U w.toFun y = kit.fillComp J D w.toFun y := by
    rw [cutFill, ite_eq_left (hCA hCy)]
    rfl
  rw [hcut]
  have hc' : kit.fillComp J D w.toFun y = kit.fillComp I P wP.toFun y := hc
  rw [hc']
  exact hy

end IsotropicDrift.Foundations.DirichletDual
