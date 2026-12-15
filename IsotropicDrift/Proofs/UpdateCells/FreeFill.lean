/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.ConstitutiveCore.FillGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.AffineReflection
import IsotropicDrift.Foundations.ConstitutiveCore.FillPlateau
import IsotropicDrift.Foundations.ConstitutiveCore.CutFill
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.WeakDerivative.Congruence

/-!
# The free fill of an affine function is an `H¹` function, linear in the slope

The free fill `G` of `g(x) = p · x` on a cube (Section 11) lies in `H¹`, and
it depends linearly on `p` almost everywhere (Section 11, "linear in `p`").
-/

public section

open MeasureTheory Filter Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.UpdateCells

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}
  {kit : Kit d}

/-- The pairing with a basis vector is the coordinate. -/
theorem vecDot_basisVec_eq (j : Fin d) : vecDot (basisVec j) = fun y => y j := by
  funext y
  simp [vecDot, basisVec, Pi.single_apply]

private theorem vecDot_eq_sum (pp y : Vec d) :
    vecDot pp y = ∑ j, pp j * vecDot (basisVec j) y := by
  simp only [vecDot_basisVec_eq]
  rfl

/-- The free fill of an affine function on a cube is an `H¹` function. -/
theorem exists_h1_freeFill (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S N H) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ β' ∈ H, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    {c : Vec d} {L : ℝ} (hL : 0 < L) (hsize : 8 * uStar H (cube c L) ≤ L) (pp : Vec d) :
    ∃ G : H1Function (cube c L), G.toFun = freeFill kit H c L (vecDot pp) := by
  classical
  let U := cube c L
  let A := fillComponents H U
  let I := labelsInside H 3.6 A
  have hU : IsOpen U := Foundations.PoincareForms.isOpen_cube c L
  have hUb :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube c L).isBoundedDomain.isBounded
  have hA : IsOpen A := isOpen_fillComponents
  have hA3 : A ⊆ cube c (3 * L) := fillComponents_subset_tripled hH hγ hγ' hgap hsize
  have hI : I.Finite := finite_labelsInside_fillComponents hH hUb hγ hγ' hgap
  have hAi : A = fillBalls I 3.6 := (fillBalls_labelsInside_fillComponents hH).symm
  obtain ⟨w, hw, -⟩ := exists_h1_reflected_linear_datum c hL pp
  let wA := w.restrict hA hA3
  have hwA : wA.toFun = fun x => vecDot pp (foldCube c L x) :=
    (H1Function.restrict_toFun w hA hA3).trans hw
  obtain ⟨DΦ, -, -, -, hW10, -⟩ :=
    (hfill hstand N I A (fillHypII_fillComponents hH
      ⟨hU, Or.inl ⟨c, L, hL, rfl⟩⟩ hI).1).2.2.2 wA (Or.inl hAi)
  obtain ⟨δ, hδ, -⟩ := exists_h10_of_isW10pIn hW10
  obtain ⟨g, hgv, -⟩ := exists_h1_linear_datum hU hUb pp
  let δU : H1Function U :=
    (δ.zeroExtendToH1 isOpen_univ hA (subset_univ A)).restrict hU (subset_univ U)
  let W₀ : H1Function U := g + δU
  have hv : W₀.toFun =ᵐ[volume.restrict U] freeFill kit H c L (vecDot pp) := by
    have hδ' := (ae_restrict_iff' hA.measurableSet).mp hδ
    filter_upwards [ae_restrict_mem hU.measurableSet,
      ae_mono (Measure.restrict_le_self : volume.restrict U ≤ volume) hδ'] with x hx hxδ
    have hδU : δU.toFun x = A.indicator δ.toH1Function.toFun x := by
      simp only [δU, H1Function.restrict_toFun, H10Function.zeroExtendToH1_toFun]
    have hW : W₀.toFun x = vecDot pp x + A.indicator δ.toH1Function.toFun x := by
      simp only [W₀, H1Function.add_toFun, hgv, hδU]
    change W₀.toFun x = if x ∈ A then
      kit.fillComp I A (fun y => vecDot pp (foldCube c L y)) x else vecDot pp x
    rw [hW]
    by_cases hxA : x ∈ A
    · rw [ite_eq_left hxA, indicator_of_mem hxA]
      have h1 := hxδ hxA
      have hfold : wA.toFun x = vecDot pp x := by
        rw [hwA]
        change vecDot pp (foldCube c L x) = _
        rw [foldCube_eq_cubeFold hL (hA3 hxA), Foundations.PoincareForms.cubeFold_of_mem c hx]
      rw [h1, hfold, ← hwA]
      ring
    · rw [ite_eq_right hxA, indicator_of_notMem hxA, add_zero]
  have hmem : MemLp (freeFill kit H c L (vecDot pp)) 2 (volume.restrict U) := W₀.memL2.ae_eq hv
  have hloc {a : Vec d → ℝ} (ha : MemLp a 2 (volume.restrict U)) :
      LocallyIntegrableOn a U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable (by norm_num))
  exact ⟨⟨freeFill kit H c L (vecDot pp), W₀.grad, hmem, W₀.gradMemL2, fun i =>
    (W₀.hasWeakPartialDerivOn i).congr_value_ae hU.measurableSet (hloc W₀.memL2) (hloc hmem)
      (hloc (W₀.gradMemL2 i)) hv⟩, rfl⟩

/-- The component fill of a finite combination is the combination of the fills. -/
private theorem fillComp_sum (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    {I : Set (Label d)} {A : Set (Vec d)} (hI : FillHypII p N I A)
    (w : Fin d → H1Function A) (a : Vec d) (s : Finset (Fin d)) :
    ∃ S : H1Function A, S.toFun = (fun x => ∑ j ∈ s, a j * w j x) ∧
      kit.fillComp I A S.toFun =ᵐ[volume.restrict A]
        fun x => ∑ j ∈ s, a j * kit.fillComp I A (w j).toFun x := by
  classical
  have hlin := (hfill hstand N I A hI).1
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_, ?_⟩
      · funext x
        simp only [Finset.sum_empty]
        rfl
      · have h := hlin 0 0 (-1)
        have e : (fun x => (0 : H1Function A) x + -1 * (0 : H1Function A) x) =
            (0 : H1Function A).toFun := by
          funext x
          change (0 : ℝ) + -1 * 0 = 0
          ring
        rw [e] at h
        filter_upwards [h] with x hx
        rw [hx, Finset.sum_empty]
        ring
  | insert j s hj ih =>
      obtain ⟨S, hS, hΦ⟩ := ih
      let T : H1Function A := S + a j • w j
      have hT : T.toFun = fun x => S x + a j * w j x := by
        funext x
        simp only [T, H1Function.add_toFun, H1Function.smul_toFun]
      refine ⟨T, ?_, ?_⟩
      · rw [hT]
        funext x
        rw [Finset.sum_insert hj, hS, add_comm]
      · rw [hT]
        filter_upwards [hlin S (w j) (a j), hΦ] with x h1 h2
        rw [h1, h2, Finset.sum_insert hj, add_comm]

/-- The free fill of `p · x` is the combination `∑ p_j G_j` of the free fills of the
coordinates, almost everywhere. -/
theorem freeFill_ae_eq_sum (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S N H) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ β' ∈ H, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    {c : Vec d} {L : ℝ} (hL : 0 < L) (hsize : 8 * uStar H (cube c L) ≤ L) (pp : Vec d) :
    freeFill kit H c L (vecDot pp) =ᵐ[volume]
      fun x => ∑ j, pp j * freeFill kit H c L (vecDot (basisVec j)) x := by
  classical
  let U := cube c L
  let A := fillComponents H U
  let I := labelsInside H 3.6 A
  have hU : IsOpen U := Foundations.PoincareForms.isOpen_cube c L
  have hUb :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube c L).isBoundedDomain.isBounded
  have hA : IsOpen A := isOpen_fillComponents
  have hA3 : A ⊆ cube c (3 * L) := fillComponents_subset_tripled hH hγ hγ' hgap hsize
  have hI : I.Finite := finite_labelsInside_fillComponents hH hUb hγ hγ' hgap
  have hyp : FillHypII p N I A := (fillHypII_fillComponents hH
    ⟨hU, Or.inl ⟨c, L, hL, rfl⟩⟩ hI).1
  have hdat (q : Vec d) : ∃ w : H1Function A,
      w.toFun = fun x => vecDot q (foldCube c L x) := by
    obtain ⟨w, hw, -⟩ := exists_h1_reflected_linear_datum c hL q
    exact ⟨w.restrict hA hA3, (H1Function.restrict_toFun w hA hA3).trans hw⟩
  choose w hw using fun j : Fin d => hdat (basisVec j)
  obtain ⟨S, hS, hΦ⟩ := fillComp_sum hstand hfill hyp w pp Finset.univ
  have hSp : S.toFun = fun x => vecDot pp (foldCube c L x) := by
    rw [hS]
    funext x
    rw [vecDot_eq_sum pp]
    exact Finset.sum_congr rfl fun j _ => by rw [hw j]
  have hae : ∀ᵐ x ∂volume, x ∈ A → kit.fillComp I A (fun y => vecDot pp (foldCube c L y)) x =
      ∑ j, pp j * kit.fillComp I A (fun y => vecDot (basisVec j) (foldCube c L y)) x := by
    refine (ae_restrict_iff' hA.measurableSet).mp ?_
    rw [← hSp]
    filter_upwards [hΦ] with x hx
    rw [hx]
    exact Finset.sum_congr rfl fun j _ => by rw [hw j]
  filter_upwards [hae] with x hx
  by_cases hxA : x ∈ A
  · have h1 (q : Vec d) : freeFill kit H c L (vecDot q) x =
        kit.fillComp I A (fun y => vecDot q (foldCube c L y)) x := ite_eq_left hxA
    simp only [h1]
    exact hx hxA
  · have h2 (q : Vec d) : freeFill kit H c L (vecDot q) x = vecDot q x := ite_eq_right hxA
    simp only [h2]
    exact vecDot_eq_sum pp x

end IsotropicDrift.UpdateCells

end
