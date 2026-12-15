/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The component domains for the constitutive fills

The free and cut fills use exactly the labels of the components meeting the
window (Section 8 and Section 11).
-/

public section

open Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)}

/-- The union of whole components of `H(3.6)` that meet the window. -/
@[expose] def fillComponents (H : Set (Label d)) (U : Set (Vec d)) : Set (Vec d) :=
  ⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x

private theorem fillComponents_subset : fillComponents H U ⊆ fillBalls H 3.6 := by
  intro y hy
  obtain ⟨x, _, hxy⟩ := mem_iUnion₂.mp hy
  exact connectedComponentIn_subset _ _ hxy

private theorem component_subset_fillComponents {x : Vec d} (hx : x ∈ fillComponents H U) :
    connectedComponentIn (fillBalls H 3.6) x ⊆ fillComponents H U := by
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
  rw [← connectedComponentIn_eq hxy]
  exact fun z hz => mem_iUnion₂.mpr ⟨y, hy, hz⟩

/-- The component union is open, even when the window is not. -/
theorem isOpen_fillComponents : IsOpen (fillComponents H U) := by
  have ho : IsOpen (fillBalls H 3.6) := isOpen_biUnion fun β _ => isOpen_eBall β.center _
  exact isOpen_biUnion fun _ _ => ho.connectedComponentIn

/-- Inside the window, the component union agrees with `H(3.6)`. -/
theorem inter_fillComponents :
    U ∩ fillComponents H U = U ∩ fillBalls H 3.6 := by
  apply Subset.antisymm (inter_subset_inter_right _ fillComponents_subset)
  intro x hx
  exact ⟨hx.1, mem_iUnion₂.mpr ⟨x, ⟨hx.2, hx.1⟩, mem_connectedComponentIn hx.2⟩⟩

/-- The balls of the labels selected for the fill cover exactly the chosen
components (Section 8). -/
theorem fillBalls_labelsInside_fillComponents (hH : IsAdmissibleHierarchy p.S N H) :
    fillBalls (labelsInside H 3.6 (fillComponents H U)) 3.6 = fillComponents H U := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    exact hβ.2 hxβ
  · intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp (fillComponents_subset hx)
    exact mem_iUnion₂.mpr ⟨β, ⟨hβ, (ball_subset_component (by norm_num) hH hβ hxβ).trans
      (component_subset_fillComponents hx)⟩, hxβ⟩

/-- The selected labels are finite. Every selected ball is in a component with
diameter at most `8 u_*` that meets the bounded window (Section 11). -/
theorem finite_labelsInside_fillComponents (hH : IsAdmissibleHierarchy p.S N H)
    (hU : Bornology.IsBounded U) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius)) :
    (labelsInside H 3.6 (fillComponents H U)).Finite := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Vec d)).mp hU
  let U' := Metric.closedBall (0 : Vec d) (R + 8 * uStar H U)
  have hUb : Bornology.IsBounded U' := Metric.isBounded_closedBall
  refine (finite_labels_meeting_ten hH hUb).subset ?_
  intro β hβ
  have hβ0 : β.center ∈ eBall β.center (3.6 * (cRad d * β.radius)) := by
    change vecEuclideanNorm (β.center - β.center) < _
    rw [sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
    exact mul_pos (by norm_num) (expanded_radius_pos hH hβ.1)
  obtain ⟨x, hx, hβx⟩ := mem_iUnion₂.mp (hβ.2 hβ0)
  have hd := diameter_component_fill_le hH hg hg' hgap hx.1
    ⟨x, mem_connectedComponentIn hx.1, hx.2⟩ β.center hβx x (mem_connectedComponentIn hx.1)
  have hc : β.center ∈ U' := Metric.mem_closedBall.mpr <| calc
    dist β.center 0 ≤ dist β.center x + dist x 0 := dist_triangle _ _ _
    _ ≤ 8 * uStar H U + R := add_le_add
      ((dist_eq_norm _ _).trans_le ((norm_le_vecEuclideanNorm _).trans hd))
      (Metric.mem_closedBall.mp (hR hx.2))
    _ = _ := add_comm _ _
  refine ⟨hβ.1, β.center, ?_, hc⟩
  change vecEuclideanNorm (β.center - β.center) < _
  rw [sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
  exact mul_pos (by norm_num) (expanded_radius_pos hH hβ.1)

/-- The selected whole and cut domains are valid inputs to `p.fill(ii)`
(Section 8, Section 11). -/
theorem fillHypII_fillComponents (hH : IsAdmissibleHierarchy p.S N H)
    (hU : IsFillWindow U) (hfin : (labelsInside H 3.6 (fillComponents H U)).Finite) :
    let C := fillComponents H U
    let I := labelsInside H 3.6 C
    FillHypII p N I C ∧ FillHypII p N I (U ∩ C) := by
  intro C I
  have hC : fillBalls I 3.6 = C := fillBalls_labelsInside_fillComponents hH
  have hFill (D : Set (Vec d))
      (hD : D = fillBalls I 3.6 ∨ ∃ U', IsFillWindow U' ∧ D = U' ∩ fillBalls I 3.6) :
      FillHypII p N I D := by
    refine ⟨H, hH, fun _ hβ => hβ.1, hfin, ?_, ?_, hD⟩
    · rw [hC]
      exact fun _ hx => component_subset_fillComponents hx
    · rw [hC]
      exact fun β hβ hb => ⟨hβ, hb⟩
  exact ⟨hFill C (Or.inl hC.symm), hFill (U ∩ C)
    (Or.inr ⟨U, hU, congrArg (U ∩ ·) hC.symm⟩)⟩

end IsotropicDrift.Foundations.ConstitutiveCore
