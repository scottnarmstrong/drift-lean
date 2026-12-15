/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CutFill
public import IsotropicDrift.Foundations.ConstitutiveCore.Reflection
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.WeakDerivative.Congruence

/-!
# The gradients of the constitutive fills vanish on the plateaux

The free fill uses the reflected datum while the cut fill uses the
zero-trace discrepancy (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)} {kit : Kit d}

private theorem ae_grad_zero_of_const {D : Set (Vec d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (w : H1Function D) {c : ℝ} (hw : w.toFun =ᵐ[volume.restrict D] fun _ => c) :
    w.grad =ᵐ[volume.restrict D] 0 := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hDb.measure_lt_top⟩
  let v := H1Function.const (U := D) c
  have h := RoughDrift.grad_ae_eq_of_ae_eq hD w v hw
  filter_upwards [h] with x hx
  exact hx.trans (H1Function.grad_const c x)

/-- The components meeting the cube fit in the tripled cube, where the
even-reflection formula uses only the adjacent tiles (Section 11). -/
theorem fillComponents_subset_tripled (hH : IsAdmissibleHierarchy p.S N H)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius))
    {c : Vec d} {L : ℝ} (hL : 8 * uStar H (cube c L) ≤ L) :
    fillComponents H (cube c L) ⊆ cube c (3 * L) := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy
  have hdist := diameter_component_fill_le hH hg hg' hgap hx.1
    ⟨x, mem_connectedComponentIn hx.1, hx.2⟩ y hxy x (mem_connectedComponentIn hx.1)
  apply mem_univ_pi.mpr
  intro i
  obtain ⟨hl, hr⟩ := mem_univ_pi.mp hx.2 i
  have hi : |y i - x i| ≤ 8 * uStar H (cube c L) :=
    (norm_le_pi_norm (y - x) i).trans ((norm_le_vecEuclideanNorm _).trans hdist)
  obtain ⟨ha, hb⟩ := abs_le.mp hi
  exact ⟨by linarith only [hl, ha, hL], by linarith only [hr, hb, hL]⟩

/-- A choice of the weak gradient of the free lift supplied by the repaired
Dirichlet relation is zero almost everywhere on the filling plateaux (Section 11). -/
theorem freeFill_gradient_zero (hd : 0 < d) (hstand : κ.Standing p)
    (hfill : FillIISpec κ p kit.fillComp) (hH : IsAdmissibleHierarchy p.S N H)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ β' ∈ H, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    {c : Vec d} {L : ℝ} (hL : 0 < L) (hsize : 8 * uStar H (cube c L) ≤ L)
    (g w : H1Function (cube c L)) (hw : w.toFun = freeFill kit H c L g.toFun) :
    w.grad =ᵐ[volume.restrict (cube c L ∩ fillBalls H 3.20)] 0 := by
  classical
  let U := cube c L
  let C := fillComponents H U
  let I := labelsInside H 3.6 C
  have hU : IsOpen U := PoincareForms.isOpen_cube c L
  have hUb := (PoincareForms.isOpenBoundedConvexDomain_cube c L).isBoundedDomain.isBounded
  have hC : IsOpen C := isOpen_fillComponents
  have hC3 : C ⊆ cube c (3 * L) := fillComponents_subset_tripled hH hγ hγ' hgap hsize
  have hfin : I.Finite := finite_labelsInside_fillComponents hH hUb hγ hγ' hgap
  obtain ⟨v, hv⟩ := exists_h1_foldCube hd hL g
  let f := fun x => g.toFun (foldCube c L x)
  have hloc {a : Vec d → ℝ} (ha : MemLp a 2 (volume.restrict (cube c (3 * L)))) :
      LocallyIntegrableOn a (cube c (3 * L)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable (by norm_num))
  have hfm : MemLp f 2 (volume.restrict (cube c (3 * L))) := v.memL2.ae_eq hv
  have hfg : HasWeakGradientOn (cube c (3 * L)) f v.grad := fun i =>
    (v.hasWeakPartialDerivOn i).congr_value_ae (PoincareForms.isOpen_cube c _).measurableSet
      (hloc v.memL2) (hloc hfm) (hloc (v.gradMemL2 i)) hv
  let v' : H1Function (cube c (3 * L)) := ⟨f, v.grad, hfm, v.gradMemL2, hfg⟩
  let wC := v'.restrict hC hC3
  have hf := (fillHypII_fillComponents hH ⟨hU, Or.inl ⟨c, L, hL, rfl⟩⟩ hfin).1
  obtain ⟨_, _, _, _, _, _, _, hplat, _⟩ :=
    (hfill hstand N I C hf).2.2.2 wC
      (Or.inl (fillBalls_labelsInside_fillComponents hH).symm)
  have heq : U ∩ fillBalls H 3.20 = ⋃ β ∈ I,
      U ∩ eBall β.center (3.20 * (cRad d * β.radius)) := by
    apply Subset.antisymm
    · rintro x ⟨hxU, hx⟩
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
      have h36 : x ∈ eBall β.center (3.6 * (cRad d * β.radius)) :=
        (show vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius) from hxβ).trans
          (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))
      have hxH : x ∈ fillBalls H 3.6 := mem_iUnion₂.mpr ⟨β, hβ, h36⟩
      have hβI : β ∈ I := ⟨hβ, fun y hy => mem_iUnion₂.mpr
        ⟨x, ⟨hxH, hxU⟩, ball_subset_component (by norm_num) hH hβ h36 hy⟩⟩
      exact mem_iUnion₂.mpr ⟨β, hβI, hxU, hxβ⟩
    · intro x hx
      obtain ⟨β, hβ, hxU, hxβ⟩ := mem_iUnion₂.mp hx
      exact ⟨hxU, mem_iUnion₂.mpr ⟨β, hβ.1, hxβ⟩⟩
  rw [heq]
  apply (ae_eq_restrict_biUnion_iff (fun β => U ∩ eBall β.center (3.20 * (cRad d * β.radius)))
    hfin.countable _ _).2
  intro β hβ
  let B := eBall β.center (3.20 * (cRad d * β.radius))
  have hD : IsOpen (U ∩ B) := hU.inter (isOpen_eBall _ _)
  have hBC : B ⊆ C := by
    intro x hx
    apply hβ.2
    exact (show vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius) from hx).trans
      (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ.1))
  have hsub : U ∩ B ⊆ U := inter_subset_left
  obtain ⟨k, hk⟩ := hplat β hβ
  apply ae_grad_zero_of_const hD (hUb.subset hsub) (w.restrict hD hsub)
  filter_upwards [ae_restrict_mem hD.measurableSet,
    ae_mono (Measure.restrict_le_self : volume.restrict (U ∩ B) ≤ volume) hk] with x hx hkx
  rw [H1Function.restrict_toFun, hw]
  have hxc := hBC hx.2
  change (if x ∈ C then kit.fillComp I C f x else g x) = k
  rw [ite_eq_left hxc]
  have hval : wC.toFun = f := H1Function.restrict_toFun v' hC hC3
  simpa only [indicator_of_mem hxc, hval] using hkx hx.2

end IsotropicDrift.Foundations.ConstitutiveCore
