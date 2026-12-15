/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.LabelCount
import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Foundations.FacesCore.Obstacles
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-! # The nominal obstacle pairs in the parent and the pasted endpoint (Section 10) -/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem nominal_list_union_eq_ballUnion (I : Set (Label d)) (t : ℝ) :
    listUnion t (nominalList I) = ballUnion t I := by
  ext x
  simp only [listUnion, nominalList, ballUnion, mem_iUnion, exists_prop, exists_mem_image]

private theorem ballUnion_mono_of_nonneg_radius {I : Set (Label d)} {a b : ℝ}
    (hI : ∀ β ∈ I, 0 ≤ β.radius) (hab : a ≤ b) :
    ballUnion a I ⊆ ballUnion b I := by
  intro x hx
  obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨β, hβ, eBall_mono_radius _ (mul_le_mul_of_nonneg_right hab (hI β hβ)) hb⟩

/-- The two fixed obstacles on any interior nominal list are nested. The larger one
lies in the closed six-radius balls and the smaller one contains the dilates of the
removed set associated with this list. -/
theorem nominal_face_pair (hd : 3 ≤ d) :
    ForHierarchyScales d fun K _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (y : Vec d) (R : ℝ) (I : Set (Label d)), I ⊆ H →
      (∀ β ∈ I, eBall β.center (K.rSep * β.radius) ⊆ cube y R) →
      let K₁ := closure (fixedObstacle 2.05 (nominalList I))
      let K₂ := closure (fixedObstacle 2.50 (nominalList I))
      I.Finite ∧ ballUnion 1.51 I ⊆ K₁ ∧ K₁ ⊆ K₂ ∧
        K₂ ⊆ (⋃ β ∈ I, closedEBall β.center (6 * (cRad d * β.radius))) ∧
        (∀ β ∈ I, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ cube y R) := by
  have hg : ForHierarchyScales d (fun _ _ S => gHole S ≤ 1 / 10000) := by
    apply forHierarchyScales_fixed_geometry
    intro K α S _ _ hp hsmall
    exact (small_gHole hp hsmall).trans (by norm_num)
  apply ((fixed_sandwich hd).and hg).mono
  intro K α S ⟨hsand, hg⟩ n H hH y R I hI hdet K₁ K₂
  have hc : 0 < cRad d := by unfold cRad; positivity
  have hsep : 0 < K.rSep := (mul_pos (by norm_num) hc).trans_le K.rSep_ge
  have hr (β : Label d) (hβ : β ∈ I) : 0 < β.radius := (hH.1.1 β (hI hβ)).1
  have hIfin : I.Finite := by
    have hbound := (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube y R).isBoundedDomain.isBounded
    exact (hH.1.2 _ hbound).subset fun β hβ => ⟨hI hβ, hdet β hβ (eBall_center_mem (mul_pos hsep (hr β hβ)))⟩
  let _ : Fintype I := hIfin.fintype
  have hIH : IsHierarchy n I :=
    ⟨fun β hb => hH.1.1 β (hI hb), fun U hU =>
      (hH.1.2 U hU).subset fun β hb => ⟨hI hb.1, hb.2⟩⟩
  have hl : IsRescaledList H 1 (nominalList I) := by
    obtain ⟨hi, ha⟩ := nominalList_isRescaledList hIH
    exact ⟨hi, fun b hb => ⟨hI (ha b hb).1, (ha b hb).2⟩⟩
  have hA : (1 : ℝ) ≤ 2 * cAttach d := by linarith only [one_le_cAttach d]
  obtain ⟨hlo₁, hup₁⟩ := hsand n H hH 1 le_rfl hA (nominalList I) hl 2.05 (by norm_num) (by norm_num)
  obtain ⟨hlo₂, hup₂⟩ := hsand n H hH 1 le_rfl hA (nominalList I) hl 2.50 (by norm_num) (by norm_num)
  have hr₀ (β : Label d) (hβ : β ∈ I) : 0 ≤ β.radius := (hr β hβ).le
  have hsmall : Real.sqrt (gHole S) ≤ 1 / 100 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    norm_num at hg ⊢
    exact hg
  refine ⟨hIfin, ?_, ?_, ?_, ?_⟩
  · rw [nominal_list_union_eq_ballUnion] at hlo₁
    exact (ballUnion_mono_of_nonneg_radius hr₀ (by norm_num : (1.51 : ℝ) ≤ 2.05)).trans
      (hlo₁.trans subset_closure)
  · apply closure_mono
    rw [nominal_list_union_eq_ballUnion] at hup₁ hlo₂
    exact hup₁.trans ((ballUnion_mono_of_nonneg_radius hr₀ (by linarith only [hsmall])).trans hlo₂)
  · have hrad : (1 : ℝ) ≤ 2 * cRad d := by
      unfold cRad
      have hp : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
      linarith only [hp]
    have hρ (β : Label d) (hβ : β ∈ I) : β.radius ≤ β.radius ∧ β.radius ≤ 2 * cRad d * β.radius :=
      ⟨le_rfl, le_mul_of_one_le_left (hr₀ β hβ) hrad⟩
    refine (Foundations.FacesCore.faceObstacle_subset_cores hr hρ hg (by norm_num) le_rfl hup₂).trans ?_
    intro z hz
    obtain ⟨β, hβ⟩ := mem_iUnion.mp hz
    change vecEuclideanNorm (z - β.val.center) < 6 * (cRad d * β.val.radius) at hβ
    exact mem_iUnion₂.mpr ⟨β.val, β.property, hβ.le⟩
  · intro β hβ z hz
    apply hdet β hβ
    have hbound : 9 * (cRad d * β.radius) < K.rSep * β.radius := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right (by linarith only [K.rSep_ge, hc]) (hr β hβ)
    exact hz.trans_lt hbound

end IsotropicDrift.Construction
