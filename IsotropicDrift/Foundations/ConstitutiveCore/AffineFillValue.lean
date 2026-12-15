/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.AffineReflection
public import IsotropicDrift.Foundations.ConstitutiveCore.FillPlateau
import IsotropicDrift.Foundations.ConstitutiveCore.FillCollar
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization

/-!
# The value of an affine free lift

The value range on each entire component stays between the infimum and
supremum of the reflected linear datum there. The component diameter gives
the error bound with factor eight (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open IsotropicDrift.Construction
open scoped ENNReal

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {kit : Kit d}

/-- The second affine datum bound in Section 11, on the Sobolev representative. -/
theorem affineFreeFill_value_le (hd : 0 < d) (hstand : κ.Standing p)
    (hfill : FillIISpec κ p kit.fillComp) (hH : IsAdmissibleHierarchy p.S N H)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ β' ∈ H, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    {c : Vec d} {L : ℝ} (hL : 0 < L) (hsize : 8 * uStar H (cube c L) ≤ L)
    (pp : Vec d) :
    ∀ᵐ x ∂volume.restrict (cube c L),
      |freeFill kit H c L (vecDot pp) x - vecDot pp x| ≤
        8 * uStar H (cube c L) * vecEuclideanNorm pp := by
  classical
  let U := cube c L
  let A := fillComponents H U
  let J := labelsInside H 3.6 A
  let b := 8 * uStar H U * vecEuclideanNorm pp
  let G := freeFill kit H c L (vecDot pp)
  let f := fun y => vecDot pp (foldCube c L y)
  let B (β : Label d) := connectedComponentIn (fillBalls H 3.6) β.center
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg (by norm_num) (uStar_nonneg hH)) (vecEuclideanNorm_nonneg pp)
  have hU : IsOpen U := PoincareForms.isOpen_cube c L
  have hUb := (PoincareForms.isOpenBoundedConvexDomain_cube c L).isBoundedDomain.isBounded
  have hA : IsOpen A := isOpen_fillComponents
  have hA3 : A ⊆ cube c (3 * L) := fillComponents_subset_tripled hH hγ hγ' hgap hsize
  have hJ : J.Finite := finite_labelsInside_fillComponents hH hUb hγ hγ' hgap
  have hJcover : fillBalls J 3.6 = A := fillBalls_labelsInside_fillComponents hH
  have hHopen : IsOpen (fillBalls H 3.6) := isOpen_biUnion fun β _ => isOpen_eBall β.center _
  have hcenter (β : Label d) (hβ : β ∈ J) :
      β.center ∈ eBall β.center (3.6 * (cRad d * β.radius)) := by
    change vecEuclideanNorm (β.center - β.center) < _
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_pos (by norm_num) (expanded_radius_pos hH hβ.1)
  have hβH (β) (hβ : β ∈ J) : β.center ∈ fillBalls H 3.6 :=
    mem_iUnion₂.mpr ⟨β, hβ.1, hcenter β hβ⟩
  have hBC (β) (hβ : β ∈ J) : B β ⊆ A := by
    obtain ⟨x, hx, hxc⟩ := mem_iUnion₂.mp (hβ.2 (hcenter β hβ))
    change connectedComponentIn (fillBalls H 3.6) β.center ⊆ A
    rw [← connectedComponentIn_eq hxc]
    exact fun y hy => mem_iUnion₂.mpr ⟨x, hx, hy⟩
  have hBd (β) (hβ : β ∈ J) :
      ∀ x ∈ B β, ∀ y ∈ B β, vecEuclideanNorm (x - y) ≤ 8 * uStar H U := by
    obtain ⟨z, hz, hzc⟩ := mem_iUnion₂.mp (hβ.2 (hcenter β hβ))
    exact diameter_component_fill_le hH hγ hγ' hgap (hβH β hβ)
      ⟨z, (connectedComponentIn_eq hzc) ▸ mem_connectedComponentIn hz.1, hz.2⟩
  have hdist (β) (hβ : β ∈ J) {x y : Vec d} (hx : x ∈ U ∩ B β) (hy : y ∈ B β) :
      |f y - vecDot pp x| ≤ b := by
    dsimp only [f]
    rw [foldCube_eq_cubeFold hL (hA3 (hBC β hβ hy))]
    have hlin : vecDot pp (PoincareForms.cubeFold c L y) - vecDot pp x =
        vecDot pp (PoincareForms.cubeFold c L y - x) := by
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hlin]
    refine (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans ?_
    have he := (PoincareForms.vecEuclideanNorm_cubeFold_sub_le_of_mem c hL hx.1 y).trans
      (hBd β hβ y hy x hx.2)
    exact (mul_le_mul_of_nonneg_left he (vecEuclideanNorm_nonneg _)).trans_eq (mul_comm _ _)
  have hcover : U ∩ A = ⋃ β ∈ J, U ∩ B β := by
    apply Subset.antisymm
    · rintro x ⟨hxU, hxA⟩
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp (hJcover.symm ▸ hxA : x ∈ fillBalls J 3.6)
      exact mem_iUnion₂.mpr ⟨β, hβ, hxU,
        ball_subset_component (by norm_num) hH hβ.1 (hcenter β hβ) hxβ⟩
    · intro x hx
      obtain ⟨β, hβ, hxU, hxβ⟩ := mem_iUnion₂.mp hx
      exact ⟨hxU, hBC β hβ hxβ⟩
  obtain ⟨w, hw, _⟩ := exists_h1_reflected_linear_datum c hL pp
  let wA := w.restrict hA hA3
  have hwA : wA.toFun = f := (H1Function.restrict_toFun w hA hA3).trans hw
  have hF := hfill hstand N J A
    (fillHypII_fillComponents hH ⟨hU, Or.inl ⟨c, L, hL, rfl⟩⟩ hJ).1
  have hlocal : ∀ᵐ x ∂volume.restrict (U ∩ A), |G x - vecDot pp x| ≤ b := by
    rw [hcover]
    apply (ae_restrict_biUnion_iff (fun β => U ∩ B β) hJ.countable _).2
    intro β hβ
    let C := B β
    let I := labelsInside H 3.6 C
    have hC : IsOpen C := hHopen.connectedComponentIn
    have hCA : C ⊆ A := hBC β hβ
    have hCC : fillBalls I 3.6 = C := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.mp hx
        exact hα.2 hxα
      · intro x hx
        obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.mp (connectedComponentIn_subset _ _ hx)
        exact mem_iUnion₂.mpr ⟨α, ⟨hα, (ball_subset_component (by norm_num) hH hα hxα).trans
          (connectedComponentIn_eq hx).symm.le⟩, hxα⟩
    have hsubI : I ⊆ J := fun _ h => ⟨h.1, h.2.trans hCA⟩
    have hI : I.Finite := hJ.subset hsubI
    have hFill : FillHypII p N I C := by
      refine ⟨H, hH, fun _ h => h.1, hI, ?_, ?_, Or.inl hCC.symm⟩
      · rw [hCC]
        exact fun _ hx => (connectedComponentIn_eq hx).symm.le
      · rw [hCC]
        exact fun _ hα hh => ⟨hα, hh⟩
    let wC := w.restrict hC (hCA.trans hA3)
    have hwC : wC.toFun = f := (H1Function.restrict_toFun w hC (hCA.trans hA3)).trans hw
    have hwCb := (hfill hstand N I C hFill).2.2.2 wC (Or.inl hCC.symm)
    obtain ⟨_, _, _, _, _, _, _, _, _, hRange, _⟩ := hwCb
    have hRange' := (hRange hCC.symm (volume_sdiff_fillBalls_pos hd hC
      ((PoincareForms.isOpenBoundedConvexDomain_cube c (3 * L)).isBoundedDomain.isBounded.subset
        (hCA.trans hA3)) ⟨β.center, mem_connectedComponentIn (hβH β hβ)⟩
      (closure_fillBalls_subset_of_lt hH hI Subset.rfl (by norm_num)))).1
    have hCent := hβ.2 (hcenter β hβ)
    have heq : connectedComponentIn (fillBalls J 3.6) β.center = C := by
      apply Subset.antisymm
      · apply connectedComponentIn_mono
        intro x hx
        obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨α, hα.1, hxα⟩
      · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hβH β hβ)) (hJcover.symm ▸ hCA)
    have hJIC : labelsInside J 3.6 C = I := by
      ext α
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨hsubI h, h.2⟩⟩
    have hComp := hF.2.2.1 β.center (hJcover.symm ▸ hCent) wA wA
      (Or.inl hJcover.symm) (Or.inl hJcover.symm) EventuallyEq.rfl
    change kit.fillComp J A wA.toFun =ᵐ[volume.restrict
      (connectedComponentIn (fillBalls J 3.6) β.center ∩ A)]
      kit.fillComp (labelsInside J 3.6 (connectedComponentIn (fillBalls J 3.6) β.center))
        (connectedComponentIn (fillBalls J 3.6) β.center ∩ A) wA.toFun at hComp
    rw [heq, hJIC, inter_eq_left.mpr hCA] at hComp
    by_cases hne : (U ∩ C).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      let S := f '' C
      have hb₁ : BddBelow S := ⟨vecDot pp x₀ - b, by
        rintro _ ⟨y, hy, rfl⟩
        linarith only [(abs_le.mp (hdist β hβ hx₀ hy)).1]⟩
      have hb₂ : BddAbove S := ⟨vecDot pp x₀ + b, by
        rintro _ ⟨y, hy, rfl⟩
        linarith only [(abs_le.mp (hdist β hβ hx₀ hy)).2]⟩
      have hSn : S.Nonempty := ⟨f x₀, mem_image_of_mem f hx₀.2⟩
      have hRange'' := hRange' (sInf S) (sSup S) (by
        have hme : MeasurableSet (C \ fillBalls I 3.20) :=
          hC.measurableSet.diff (isOpen_biUnion fun α _ => isOpen_eBall α.center _).measurableSet
        filter_upwards [ae_restrict_mem hme] with y hy
        have hSy : f y ∈ S := mem_image_of_mem f hy.1
        rw [show wC.toFun y = f y from congrFun hwC y]
        exact ⟨csInf_le hb₁ hSy, le_csSup hb₂ hSy⟩)
      have hjoined : ∀ᵐ x ∂volume.restrict C, sInf S ≤ kit.fillComp J A f x ∧
          kit.fillComp J A f x ≤ sSup S := by
        filter_upwards [hComp, hRange''] with x hx hx'
        rw [← hwA, hx, hwA, ← hwC]
        exact hx'
      have hD : IsOpen (U ∩ C) := hU.inter hC
      have hjoin := ae_mono (Measure.restrict_mono_set volume (inter_subset_right : U ∩ C ⊆ C)) hjoined
      filter_upwards [ae_restrict_mem hD.measurableSet, hjoin] with x hx hx'
      have hG : G x = kit.fillComp J A f x := by
        change (if x ∈ A then kit.fillComp J A f x else vecDot pp x) = _
        exact ite_eq_left (hCA hx.2)
      have hm : vecDot pp x - b ≤ sInf S := le_csInf hSn (by
        rintro _ ⟨y, hy, rfl⟩
        linarith only [(abs_le.mp (hdist β hβ hx hy)).1])
      have hM : sSup S ≤ vecDot pp x + b := csSup_le hSn (by
        rintro _ ⟨y, hy, rfl⟩
        linarith only [(abs_le.mp (hdist β hβ hx hy)).2])
      rw [hG]
      exact abs_le.mpr ⟨by linarith only [hm, hx'.1], by linarith only [hM, hx'.2]⟩
    · change ∀ᵐ x ∂volume.restrict (U ∩ C), _
      rw [not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty]
      simp only [ae_zero, eventually_bot]
  have hunion : (U ∩ A) ∪ (U \ A) = U := inter_union_sdiff _ _
  change ∀ᵐ x ∂volume.restrict U, |G x - vecDot pp x| ≤ b
  rw [← hunion, ae_restrict_union_iff]
  refine ⟨hlocal, ?_⟩
  have hme : MeasurableSet (U \ A) := hU.measurableSet.diff hA.measurableSet
  filter_upwards [ae_restrict_mem hme] with x hx
  have hG : G x = vecDot pp x := by
    change (if x ∈ A then kit.fillComp J A f x else vecDot pp x) = _
    exact ite_eq_right hx.2
  rwa [hG, sub_self, abs_zero]

end IsotropicDrift.Foundations.ConstitutiveCore
