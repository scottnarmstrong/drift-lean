/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.FillPlateau
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
public import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.WeakDerivative.Congruence

/-!
# The Sobolev representative of the filled solution

The filled solution belongs to `H¹(U)`, has the same trace as the original
solution, and has zero gradient on the filling plateaux
(Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)} {kit : Kit d}

private theorem grad_cut_plateaux {C : Set (Vec d)}
    (hH : IsAdmissibleHierarchy p.S N H) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC : C = fillComponents H U)
    (I : Set (Label d)) (hI : I = labelsInside H 3.6 C) (hIf : I.Finite)
    (w : H1Function (U ∩ C))
    (hplat : ∀ β ∈ I, ∃ k : ℝ, ∀ᵐ x ∂volume,
      x ∈ eBall β.center (3.20 * (cRad d * β.radius)) → (U ∩ C).indicator w.toFun x = k) :
    w.grad =ᵐ[volume.restrict (U ∩ fillBalls H 3.20)] 0 := by
  classical
  have heq : U ∩ fillBalls H 3.20 = ⋃ β ∈ I, U ∩ eBall β.center (3.20 * (cRad d * β.radius)) := by
    apply Subset.antisymm
    · rintro x ⟨hxU, hx⟩
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
      have h36 : x ∈ eBall β.center (3.6 * (cRad d * β.radius)) :=
        (show vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius) from hxβ).trans
          (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))
      have hxH : x ∈ fillBalls H 3.6 := mem_iUnion₂.mpr ⟨β, hβ, h36⟩
      have hβI : β ∈ I := by
        rw [hI, hC]
        exact ⟨hβ, fun y hy => mem_iUnion₂.mpr
          ⟨x, ⟨hxH, hxU⟩, ball_subset_component (by norm_num) hH hβ h36 hy⟩⟩
      exact mem_iUnion₂.mpr ⟨β, hβI, hxU, hxβ⟩
    · intro x hx
      obtain ⟨β, hβ, hxU, hxβ⟩ := mem_iUnion₂.mp hx
      rw [hI] at hβ
      exact ⟨hxU, mem_iUnion₂.mpr ⟨β, hβ.1, hxβ⟩⟩
  rw [heq]
  apply (ae_eq_restrict_biUnion_iff (fun β => U ∩ eBall β.center (3.20 * (cRad d * β.radius)))
    hIf.countable _ _).2
  intro β hβ
  let B := eBall β.center (3.20 * (cRad d * β.radius))
  have hD : IsOpen (U ∩ B) := hU.inter (isOpen_eBall _ _)
  have hβ' : β ∈ labelsInside H 3.6 C := hI ▸ hβ
  have hBC : B ⊆ C := fun _ hx => hβ'.2
    ((show vecEuclideanNorm (_ - β.center) < 3.20 * (cRad d * β.radius) from hx).trans
      (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ'.1)))
  let hsub : U ∩ B ⊆ U ∩ C := inter_subset_inter_right _ hBC
  let v := w.restrict hD hsub
  let : IsFiniteMeasure (volume.restrict (U ∩ B)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (hUb.subset inter_subset_left).measure_lt_top⟩
  obtain ⟨k, hk⟩ := hplat β hβ
  have hv : v.toFun =ᵐ[volume.restrict (U ∩ B)] (H1Function.const (U := U ∩ B) k).toFun := by
    filter_upwards [ae_restrict_mem hD.measurableSet,
      ae_mono (Measure.restrict_le_self : volume.restrict (U ∩ B) ≤ volume) hk] with x hx hkx
    rw [H1Function.restrict_toFun]
    simpa only [H1Function.const_apply, indicator_of_mem (hsub hx)] using hkx hx.2
  filter_upwards [RoughDrift.grad_ae_eq_of_ae_eq hD v (H1Function.const k) hv] with x hx
  exact hx.trans (H1Function.grad_const (U := U ∩ B) k x)

/-- The gradient and trace of `G + T(V-G)` built from the repaired Dirichlet
datum. The gradient vanishes on `U ∩ H(3.20)` if the gradient of the free
fill does (Section 11). -/
theorem exists_filledSolution (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S N H) (hU : IsFillWindow U) (hUb : Bornology.IsBounded U)
    (hfin : (labelsInside H 3.6 (fillComponents H U)).Finite)
    (G V : H1Function U) (hz : IsW10pIn 2 U (V - G).toFun (V - G).grad)
    (hG : G.grad =ᵐ[volume.restrict (U ∩ fillBalls H 3.20)] 0) :
    ∃ W : H1Function U,
      W.toFun = (fun x => G x + cutFill kit H U (fun y => V y - G y) x) ∧
      IsW10pIn 2 U (W - V).toFun (W - V).grad ∧
      W.grad =ᵐ[volume.restrict (U ∩ fillBalls H 3.20)] 0 := by
  classical
  let C := fillComponents H U
  let D := U ∩ C
  let I := labelsInside H 3.6 C
  let w := V - G
  have hD : IsOpen D := hU.1.inter isOpen_fillComponents
  obtain ⟨δ, Dw, hδ, hDδ, hDw, hww, _, hplat⟩ := exists_cutFill_change hstand hfill hH hU hfin w hz
  let δU := δ.zeroExtend hU.1 hD inter_subset_left
  let W₀ := V + δU.toH1Function
  let f := fun x => G x + cutFill kit H U (fun y => V y - G y) x
  have hv : W₀.toFun =ᵐ[volume.restrict U] f := by
    filter_upwards [hδ] with x hx
    change δU.toFun x = cutFill kit H U w.toFun x - w x at hx
    simp only [w, H1Function.sub_toFun] at hx
    simp only [W₀, f, H1Function.add_toFun, hx]
    abel
  have hmem : MemLp f 2 (volume.restrict U) := W₀.memL2.ae_eq hv
  have hloc {a : Vec d → ℝ} (ha : MemLp a 2 (volume.restrict U)) :
      LocallyIntegrableOn a U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable (by norm_num))
  let W : H1Function U := ⟨f, W₀.grad, hmem, W₀.gradMemL2, fun i =>
    (W₀.hasWeakPartialDerivOn i).congr_value_ae hU.1.measurableSet (hloc W₀.memL2) (hloc hmem)
      (hloc (W₀.gradMemL2 i)) hv⟩
  refine ⟨W, rfl, ?_, ?_⟩
  · refine ⟨δU.toH1Function.toW1pFunction, δU.hasSupportedSmoothApproximation, ?_, ?_⟩
    · rw [H1Function.toW1pFunction_toFun, H1Function.sub_toFun]
      filter_upwards [hv] with x hx
      change W₀.toFun x = W.toFun x at hx
      rw [← hx]
      simp only [W₀, H1Function.add_toFun]
      abel
    · rw [H1Function.toW1pFunction_grad, H1Function.sub_grad]
      exact Eventually.of_forall fun x => show δU.grad x = W₀.grad x - V.grad x by
        simp only [W₀, H1Function.add_grad]
        abel
  have hfdom : U ∩ fillBalls H 3.20 ⊆ D := by
    rw [show D = U ∩ fillBalls H 3.6 from inter_fillComponents]
    refine inter_subset_inter_right _ ?_
    intro x hx
    obtain ⟨β, hβ, h⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨β, hβ,
      (show vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius) from h).trans
        (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))⟩
  let WD := w.restrict hD inter_subset_left + δ.toH1Function
  have hval : WD.toFun =ᵐ[volume.restrict D] kit.fillComp I D w.toFun := by
    have ha := ae_mono (Measure.restrict_mono_set volume (show D ⊆ U from inter_subset_left)) hδ
    filter_upwards [ha, ae_restrict_mem hD.measurableSet] with x hx hxd
    change δU.toFun x = cutFill kit H U w.toFun x - w x at hx
    rw [H10Function.zeroExtend_toFun, indicator_of_mem hxd] at hx
    have he : cutFill kit H U w.toFun x = kit.fillComp I D w.toFun x := by
      change (if x ∈ C then kit.fillComp I D w.toFun x else w x) = _
      exact ite_eq_left hxd.2
    rw [he] at hx
    change (w.restrict hD inter_subset_left + δ.toH1Function).toFun x = _
    simp only [H1Function.add_toFun, H1Function.restrict_toFun, hx]
    abel
  let WD' : H1Function D := ⟨kit.fillComp I D w.toFun, Dw, WD.memL2.ae_eq hval, hDw, hww⟩
  have hplatD := grad_cut_plateaux hH hU.1 hUb rfl I rfl hfin WD' hplat
  filter_upwards [hG, hplatD, ae_mono (Measure.restrict_mono_set volume hfdom) hDδ,
      ae_mono (Measure.restrict_mono_set volume hfdom) (ae_restrict_mem hD.measurableSet)] with
    x hxG hxP hxδ hxD
  change Dw x = 0 at hxP
  change δ.grad x = Dw x - w.grad x at hxδ
  change W₀.grad x = 0
  simp only [W₀, H1Function.add_grad]
  rw [show δU.grad x = δ.grad x by rw [H10Function.zeroExtend_grad, indicator_of_mem hxD],
    hxδ, hxP]
  simp only [w, H1Function.sub_grad]
  change G.grad x = 0 at hxG
  abel_nf
  exact hxG

end IsotropicDrift.Foundations.ConstitutiveCore
