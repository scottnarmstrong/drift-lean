/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.AffineReflection
public import IsotropicDrift.Foundations.ConstitutiveCore.FillPlateau
import IsotropicDrift.Foundations.ConstitutiveCore.FillCollar
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# The gradient of an affine free lift

The whole-component fill and the exact reflection give
`|∇G| ≤ κ.C |p|` on the cube (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {kit : Kit d}

/-- The first affine datum bound in Section 11, with the whole-fill constant. -/
theorem affineFreeFill_gradient_le (hd : 0 < d) (hstand : κ.Standing p)
    (hfill : FillIISpec κ p kit.fillComp) (hH : IsAdmissibleHierarchy p.S N H)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ β' ∈ H, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    {c : Vec d} {L : ℝ} (hL : 0 < L) (hsize : 8 * uStar H (cube c L) ≤ L)
    (pp : Vec d) (G : H1Function (cube c L))
    (hG : G.toFun = freeFill kit H c L (vecDot pp)) :
    ∀ᵐ x ∂volume.restrict (cube c L),
      vecEuclideanNorm (G.grad x) ≤ κ.C * vecEuclideanNorm pp := by
  classical
  let U := cube c L
  let A := fillComponents H U
  let I := labelsInside H 3.6 A
  let B := closure (fillBalls I 3.50)
  have hU : IsOpen U := PoincareForms.isOpen_cube c L
  have hUb := (PoincareForms.isOpenBoundedConvexDomain_cube c L).isBoundedDomain.isBounded
  have hA : IsOpen A := isOpen_fillComponents
  have hA3 : A ⊆ cube c (3 * L) := fillComponents_subset_tripled hH hγ hγ' hgap hsize
  have hI : I.Finite := finite_labelsInside_fillComponents hH hUb hγ hγ' hgap
  have hBA : B ⊆ A := closure_fillBalls_subset_of_lt hH hI Subset.rfl (by norm_num)
  have hAi : A = fillBalls I 3.6 := (fillBalls_labelsInside_fillComponents hH).symm
  obtain ⟨w, hw, hwbound⟩ := exists_h1_reflected_linear_datum c hL pp
  let wA := w.restrict hA hA3
  have hwA : wA.toFun = fun x => vecDot pp (foldCube c L x) :=
    (H1Function.restrict_toFun w hA hA3).trans hw
  have hwAb : ∀ᵐ x ∂volume.restrict A, vecEuclideanNorm (wA.grad x) ≤ vecEuclideanNorm pp :=
    ae_mono (Measure.restrict_mono_set volume hA3) hwbound
  obtain ⟨DΦ, hm, hgm, hg, _, hsupport, _, _, _, hc, _⟩ :=
    (hfill hstand N I A (fillHypII_fillComponents hH
      ⟨hU, Or.inl ⟨c, L, hL, rfl⟩⟩ hI).1).2.2.2 wA (Or.inl hAi)
  let Φ : H1Function A := ⟨kit.fillComp I A wA.toFun, DΦ, hm, hgm, hg⟩
  have hlocal : ∀ᵐ x ∂volume.restrict (U ∩ A), G.grad x = DΦ x := by
    have hD : IsOpen (U ∩ A) := hU.inter hA
    apply RoughDrift.grad_ae_eq_of_ae_eq hD (G.restrict hD inter_subset_left)
      (Φ.restrict hD inter_subset_right)
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    rw [H1Function.restrict_toFun, hG, H1Function.restrict_toFun]
    change (if x ∈ A then kit.fillComp I A (fun x => vecDot pp (foldCube c L x)) x else vecDot pp x) =
      kit.fillComp I A wA.toFun x
    rw [ite_eq_left hx.2, hwA]
  obtain ⟨g, hgv, hgg⟩ := exists_h1_linear_datum hU hUb pp
  have houter : ∀ᵐ x ∂volume.restrict (U \ B), G.grad x = pp := by
    have hD : IsOpen (U \ B) := hU.sdiff isClosed_closure
    have he := RoughDrift.grad_ae_eq_of_ae_eq hD (G.restrict hD sdiff_subset)
      (g.restrict hD sdiff_subset) (by
        filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
        rw [H1Function.restrict_toFun, H1Function.restrict_toFun, hG, hgv]
        change (if x ∈ A then kit.fillComp I A (fun x => vecDot pp (foldCube c L x)) x else vecDot pp x) =
          vecDot pp x
        split_ifs with h
        · rw [← hwA, hsupport x h hx.2]
          rw [hwA]
          change vecDot pp (foldCube c L x) = _
          rw [foldCube_eq_cubeFold hL (hA3 h), PoincareForms.cubeFold_of_mem c hx.1]
        · rfl)
    have he' : G.grad =ᵐ[volume.restrict (U \ B)] (fun _ => pp) := by
      simpa only [H1Function.restrict_grad, hgg] using he
    exact he'
  have hpos : 0 ≤ κ.C * vecEuclideanNorm pp :=
    mul_nonneg (zero_le_one.trans κ.one_le_C) (vecEuclideanNorm_nonneg pp)
  have hDb : ∀ᵐ x ∂volume.restrict (U ∩ A), vecEuclideanNorm (G.grad x) ≤ κ.C * vecEuclideanNorm pp := by
    by_cases hne : A.Nonempty
    · have hLp := (hc hAi (volume_sdiff_fillBalls_pos hd
        hA ((PoincareForms.isOpenBoundedConvexDomain_cube c (3 * L)).isBoundedDomain.isBounded.subset hA3)
        hne (closure_fillBalls_subset_of_lt hH hI Subset.rfl (by norm_num)))).2
      have hwM : MemVectorL2On A wA.grad := wA.gradMemL2
      have hΦM : MemVectorL2On A DΦ := hgm
      have hwtop : vecLpNorm ⊤ A wA.grad ≤ ENNReal.ofReal (vecEuclideanNorm pp) := by
        rw [vecLpNorm, eLpNorm_exponent_top hwM.memLp_vecEuclideanNorm.aestronglyMeasurable]
        exact eLpNormEssSup_le_of_ae_bound (hwAb.mono fun _ hx =>
          (Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)).trans_le hx)
      have hΦtop : vecLpNorm ⊤ A DΦ ≤ ENNReal.ofReal (κ.C * vecEuclideanNorm pp) :=
        (hLp.trans (mul_le_mul_right hwtop _)).trans_eq (ENNReal.ofReal_mul (zero_le_one.trans κ.one_le_C)).symm
      have hnorm : ∀ᵐ x ∂volume.restrict A, ‖vecEuclideanNorm (DΦ x)‖ₑ ≤
          ENNReal.ofReal (κ.C * vecEuclideanNorm pp) :=
        (ae_le_eLpNormEssSup (f := fun x => vecEuclideanNorm (DΦ x))).mono fun _ hx =>
          hx.trans (by simpa only [vecLpNorm, eLpNorm_exponent_top hΦM.memLp_vecEuclideanNorm.aestronglyMeasurable]
          using hΦtop)
      have hnorm' : ∀ᵐ x ∂volume.restrict (U ∩ A),
          ‖vecEuclideanNorm (DΦ x)‖ₑ ≤ ENNReal.ofReal (κ.C * vecEuclideanNorm pp) :=
        ae_mono (Measure.restrict_mono_set volume inter_subset_right) hnorm
      filter_upwards [hlocal, hnorm'] with x hx hx'
      rw [hx]
      apply ENNReal.ofReal_le_ofReal_iff hpos |>.mp
      simpa only [Real.enorm_eq_ofReal (vecEuclideanNorm_nonneg _)] using hx'
    · have he : A = ∅ := not_nonempty_iff_eq_empty.mp hne
      rw [he, inter_empty, Measure.restrict_empty]
      simp only [ae_zero, eventually_bot]
  have hunion : (U ∩ A) ∪ (U \ B) = U := by
    ext x
    simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun h => h.elim And.left And.left, fun hx =>
      if hb : x ∈ B then Or.inl ⟨hx, hBA hb⟩ else Or.inr ⟨hx, hb⟩⟩
  change ∀ᵐ x ∂volume.restrict U, _
  rw [← hunion, ae_restrict_union_iff]
  exact ⟨hDb, houter.mono fun x hx => by
    rw [hx]
    exact le_mul_of_one_le_left (vecEuclideanNorm_nonneg _) κ.one_le_C⟩

end IsotropicDrift.Foundations.ConstitutiveCore
