/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CutFill
public import IsotropicDrift.Foundations.PoincareForms.ZeroPoincareCube
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentTrace
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization
import PDEFoundation.Measure.LpPower
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Poincaré on the cut components

A zero-boundary function on the union of the cut components obeys
the Poincaré bound at the maximum component diameter
(Section 11).
-/

public section

open MeasureTheory Set PDE Function
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

private theorem pow_two_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  sq_le_sq.mpr (by simpa only [abs_of_nonneg ha, abs_of_nonneg (ha.trans h)] using h)

private theorem finite_piece_poincare {ι : Type*} [Fintype ι]
    {A : ι → Set (Vec d)} (ho : ∀ i, IsOpen (A i))
    (hdisj : Pairwise (Disjoint on A)) {R C : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hdiam : ∀ i, HasEuclideanDiameterLE (A i) R)
    (hP : ∀ (S : Set (Vec d)), IsOpen S → ∀ D : ℝ,
      HasEuclideanDiameterLE S D → ∀ u : H10Function S,
        eLpNorm u.toFun 2 (volume.restrict S) ≤ ENNReal.ofReal (C * D) * vecLpNorm 2 S u.grad)
    (v : H10Function (⋃ i, A i)) :
    (eLpNorm v.toFun 2 (volume.restrict (⋃ i, A i))).toReal ≤
      C * R * (vecLpNorm 2 (⋃ i, A i) v.grad).toReal := by
  have hsub (i : ι) : A i ⊆ ⋃ j, A j := subset_iUnion A i
  have hop (i : ι) : IsOpen ((⋃ j, A j) \ A i) := by
    have hEq : (⋃ j, A j) \ A i = ⋃ j ∈ {j | j ≠ i}, A j := by
      ext x
      constructor
      · rintro ⟨hx, hxi⟩
        obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
        exact mem_iUnion₂.mpr ⟨j, fun h => hxi (h ▸ hxj), hxj⟩
      · intro hx
        obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hx
        exact ⟨mem_iUnion.mpr ⟨j, hxj⟩, fun hxi => disjoint_left.mp (hdisj hji) hxj hxi⟩
    rw [hEq]
    exact isOpen_biUnion fun j _ => ho j
  have hv := v.memL2
  have hvg : MemVectorL2On (⋃ i, A i) v.grad := v.gradMemL2
  have hvsq : IntegrableOn (fun x => v.toFun x ^ 2) (⋃ i, A i) := hv.integrable_sq
  have hgsq := integrableOn_vecNormSq_of_memVectorL2On hvg
  have hpiece (i : ι) : ∫ x in A i, v.toFun x ^ 2 ≤
      (C * R) ^ 2 * ∫ x in A i, vecNormSq (v.grad x) := by
    obtain ⟨w, hw, hgw⟩ := exists_h10_restrict_of_isOpen_sdiff (ho i) (hsub i) (hop i) v
    have h := hP (A i) (ho i) R (hdiam i) w
    have hmem : MemVectorL2On (A i) w.grad := w.gradMemL2
    have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C * R)) hmem.memLp_vecEuclideanNorm.eLpNorm_ne_top
    have hreal := ENNReal.toReal_mono hf h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC hR)] at hreal
    have hsq := pow_two_mono_nonneg ENNReal.toReal_nonneg hreal
    rw [mul_pow, toReal_eLpNorm_two_sq_eq_integral_sq w.memL2,
      toReal_eLpNorm_two_sq_eq_integral_sq hmem.memLp_vecEuclideanNorm] at hsq
    simpa only [hw, hgw, vecEuclideanNorm_sq] using hsq
  have hReal : 0 ≤ C * R * (vecLpNorm 2 (⋃ i, A i) v.grad).toReal :=
    mul_nonneg (mul_nonneg hC hR) ENNReal.toReal_nonneg
  apply le_of_sq_le_sq _ hReal
  rw [mul_pow, vecLpNorm, toReal_eLpNorm_two_sq_eq_integral_sq hv,
    toReal_eLpNorm_two_sq_eq_integral_sq hvg.memLp_vecEuclideanNorm]
  simp only [vecEuclideanNorm_sq]
  rw [integral_iUnion_fintype (fun i => (ho i).measurableSet) hdisj
      (fun i => hvsq.mono_set (hsub i)),
    integral_iUnion_fintype (fun i => (ho i).measurableSet) hdisj
      (fun i => hgsq.mono_set (hsub i)), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hpiece i

/-- The zero-trace discrepancy on the cut domain has Poincaré length
at most a dimensional multiple of `u_*` (Section 11). -/
theorem exists_poincare_cutComponents (hd : 2 ≤ d) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)},
      IsAdmissibleHierarchy p.S N H → IsOpen U → Bornology.IsBounded U →
      ∀ {g : ℝ}, 0 ≤ g → g ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ g * (cRad d * γ.radius)) →
      let D := U ∩ fillComponents H U
      ∀ w : H10Function D, (eLpNorm w.toFun 2 (volume.restrict D)).toReal ≤
        B * uStar H U * (vecLpNorm 2 D w.grad).toReal := by
  obtain ⟨C, hC, hP⟩ := PoincareForms.exists_poincare_h10 d hd
  refine ⟨8 * C, by positivity, ?_⟩
  intro p N H U hH hU hUb g hg hg' hgap D w
  classical
  let Cs : Set (Set (Vec d)) := {C | ∃ x ∈ fillBalls H 3.6 ∩ U,
    C = connectedComponentIn (fillBalls H 3.6) x}
  have hfin : Cs.Finite := finite_components_meeting (by norm_num) (by norm_num) hH hUb
  let : Fintype Cs := hfin.fintype
  let A (i : Cs) := U ∩ i.val
  have hOpen : ∀ i, IsOpen (A i) := by
    rintro ⟨C, x, _, rfl⟩
    exact hU.inter ((isOpen_biUnion fun β (_ : β ∈ H) =>
      isOpen_eBall β.center (3.6 * (cRad d * β.radius))).connectedComponentIn)
  have hdisj : Pairwise (Disjoint on A) := by
    rintro ⟨C, x, _, rfl⟩ ⟨C', x', _, rfl⟩ hne
    apply disjoint_left.mpr
    intro y hy hz
    have he := (connectedComponentIn_eq hy.2).trans (connectedComponentIn_eq hz.2).symm
    exact hne (Subtype.ext he)
  have hD : (⋃ i, A i) = D := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨_, x, hx, rfl⟩, hyu, hyx⟩ := mem_iUnion.mp hy
      exact ⟨hyu, mem_iUnion₂.mpr ⟨x, hx, hyx⟩⟩
    · rintro ⟨hy, hyD⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hyD
      exact mem_iUnion.mpr ⟨⟨_, x, hx, rfl⟩, hy, hyx⟩
  have hdiam (i : Cs) : HasEuclideanDiameterLE (A i) (8 * uStar H U) := by
    obtain ⟨C', x, hx, rfl⟩ := i
    intro y hy z hz
    exact diameter_component_fill_le hH hg hg' hgap hx.1
      ⟨x, mem_connectedComponentIn hx.1, hx.2⟩ y hy.2 z hz.2
  have hp := finite_piece_poincare hOpen hdisj hC.le
    (mul_nonneg (by norm_num) (uStar_nonneg (U := U) hH)) hdiam hP
  rw [hD] at hp
  have he : C * (8 * uStar H U) = 8 * C * uStar H U := by ring
  simpa only [he] using hp w

end IsotropicDrift.Foundations.ConstitutiveCore
