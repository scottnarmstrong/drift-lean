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
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.H1.Algebra

/-!
# The cut fill and its zero-trace correction on a piece

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ}
variable {H : Set (Label d)} {U : Set (Vec d)}

private theorem cut_fill_zero_of_ae_zero {I : Set (Label d)} {P : Set (Vec d)}
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (hHyp : FillHypII p n I P) (w : H1Function P)
    (hinput : FillIIInput I P w) (hzero : w.toFun =ᵐ[volume.restrict P] 0) :
    kit.fillComp I P w.toFun =ᵐ[volume.restrict P] 0 := by
  let W := w - w
  have hW : W.toFun = fun x => w.toFun x + (-1 : ℝ) * w.toFun x := by
    funext x
    rw [H1Function.sub_toFun]
    ring
  have hz : W.toFun = 0 := by
    funext x
    change w.toFun x - w.toFun x = 0
    exact sub_self _
  have hSpec := hfill hstanding n I P hHyp
  have hLin := hSpec.1 w w (-1)
  have hPhi0 : kit.fillComp I P W.toFun =ᵐ[volume.restrict P] 0 := by
    rw [hW]
    exact hLin.mono fun x hx => hx.trans (by change _ = (0 : ℝ); ring)
  obtain ⟨_, _, _, _, _, _, _, _, hdep, _⟩ := hSpec.2.2.2 w hinput
  have hEq : w =ᵐ[volume.restrict (P \ fillBalls I 3.20)] W := by
    have hh : w.toFun =ᵐ[volume.restrict (P \ fillBalls I 3.20)] 0 :=
      ae_mono (Measure.restrict_mono_set volume sdiff_subset) hzero
    exact hh.mono fun x hx => hx.trans (congrFun hz x).symm
  exact (hdep W hEq).trans hPhi0

/-- On each piece the cut fill has the quantitative one-piece gradient
bound and differs from the datum by a zero-trace function on that piece.
It vanishes almost everywhere on any piece where the datum vanishes. -/
theorem cutFill_on_piece (hH : IsAdmissibleHierarchy p.S n H)
    (hU : IsFillWindow U)
    (hAb : Bornology.IsBounded
      (⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y))
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (w : H1Function U)
    (hw : ∃ w₀ : H10Function U, w₀.toFun =ᵐ[volume.restrict U] w.toFun)
    (tw : H1Function U) (htw : tw.toFun =ᵐ[volume.restrict U] cutFill kit H U w.toFun)
    {x : Vec d} (hx : x ∈ fillBalls H 3.6 ∩ U) :
    let C := connectedComponentIn (fillBalls H 3.6) x
    let I := labelsInside H 3.6 C
    let P := U ∩ C
    (∃ v : H10Function P,
      v.toFun =ᵐ[volume.restrict P] (fun y => w.toFun y - tw.toFun y) ∧
      v.grad =ᵐ[volume.restrict P] (fun y => w.grad y - tw.grad y)) ∧
    vecLpNorm 2 P tw.grad ≤ ENNReal.ofReal (κ.C ^ (n + 1)) *
      vecLpNorm 2 (P \ fillBalls I 3.20) w.grad ∧
    (w.toFun =ᵐ[volume.restrict P] 0 → tw.toFun =ᵐ[volume.restrict P] 0) := by
  classical
  intro C I P
  let A := ⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y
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
  have htw' : tw.toFun =ᵐ[volume.restrict P] cutFill kit H U w.toFun :=
    ae_mono (Measure.restrict_mono_set volume hPU) htw
  have htwP : tw.toFun =ᵐ[volume.restrict P] kit.fillComp J D w.toFun := by
    filter_upwards [htw', ae_restrict_mem hPo.measurableSet] with y he hy
    refine he.trans ?_
    rw [cutFill, ite_eq_left (hCA hy.2)]
    rfl
  have hval : tw.toFun =ᵐ[volume.restrict P] kit.fillComp I P wP.toFun :=
    htwP.trans hcomp
  have hSpec := hfill hstanding n I P hP
  obtain ⟨DΦ, hF, hDF, hW, hzeroDiff, _, hnorm, _⟩ := hSpec.2.2.2 wP hwP
  let uΦ : H1Function P := ⟨kit.fillComp I P wP.toFun, DΦ, hF, hDF, hW⟩
  let twP := tw.restrict hPo hPU
  have hgrad : tw.grad =ᵐ[volume.restrict P] DΦ :=
    RoughDrift.grad_ae_eq_of_ae_eq hPo twP uΦ hval
  refine ⟨?_, ?_, fun hz => hval.trans (cut_fill_zero_of_ae_zero hfill hstanding hP wP hwP hz)⟩
  · obtain ⟨v, ⟨hvs⟩, hv, _⟩ := hzeroDiff
    let v₀ := v.toH1Function.toH10Function (by
      change v.toH1Function.toW1pFunction.SupportedSmoothApproximation
      rwa [W1pFunction.toW1pFunction_toH1Function])
    obtain ⟨v₁, hv₁⟩ := exists_h10_smul (-1) v₀
    have heq : v₁.toFun =ᵐ[volume.restrict P] (wP - twP).toFun := by
      filter_upwards [hv, hval] with y hvy hty
      change v₁.toH1Function.toFun y = w.toFun y - tw.toFun y
      rw [hv₁, H1Function.smul_toFun]
      change (-1 : ℝ) * v.toFun y = w.toFun y - tw.toFun y
      change v.toFun y = kit.fillComp I P wP.toFun y - w.toFun y at hvy
      rw [hvy, ← hty]
      ring
    exact ⟨v₁, heq, RoughDrift.grad_ae_eq_of_ae_eq hPo v₁.toH1Function (wP - twP) heq⟩
  · have he := eLpNorm_congr_ae (hgrad.mono fun y hy => congrArg vecEuclideanNorm hy) (p := 2)
    change vecLpNorm 2 P tw.grad = vecLpNorm 2 P DΦ at he
    exact he.trans_le hnorm

end IsotropicDrift.Foundations.DirichletCore
