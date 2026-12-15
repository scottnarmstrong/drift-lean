/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
public import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Components meeting the comparison domain

The paper, Section 11.
-/

public section

open Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)}

private theorem enclosure_of_admissible {a g : ℝ}
    (hH : IsAdmissibleHierarchy p.S N H) (ha : 0 < a) (ha' : a ≤ 10)
    (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius))
    {x : Vec d} (hx : x ∈ fillBalls H a) :
    let C := connectedComponentIn (fillBalls H a) x
    ∃ β ∈ H, eBall β.center (a * (cRad d * β.radius)) ⊆ C ∧
      C ⊆ eBall β.center (a * (1 + 3 * g) * (cRad d * β.radius)) := by
  have hsep : ∀ β ∈ H, ∀ γ ∈ H, β ≠ γ → β.generation = γ.generation →
      2 * (a * (cRad d * β.radius) + a * (cRad d * γ.radius)) ≤
        vecEuclideanNorm (β.center - γ.center) := by
    intro β hβ γ hγ hne he
    refine (le_trans ?_ (hH.2.1 β hβ γ hγ hne he))
    rw [show 2 * (a * (cRad d * β.radius) + a * (cRad d * γ.radius)) =
      (2 * a * cRad d) * (β.radius + γ.radius) by ring]
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (hH.1.1 β hβ).1.le (hH.1.1 γ hγ).1.le)
    refine le_trans ?_ p.K.rSep_ge
    apply mul_le_mul_of_nonneg_right (by linarith only [ha'])
    unfold cRad
    positivity
  obtain ⟨β, hβ, hb, he, _⟩ := exists_top_label_enclosing_component ha hg
    (hg'.trans (by norm_num)) (fun β hβ => expanded_radius_pos hH hβ)
    (fun β hβ => (hH.1.1 β hβ).2.2) hsep hgap hx
  exact ⟨β, hβ, hb, he⟩

private theorem isAdmissibleHierarchy_mono (hH : IsAdmissibleHierarchy p.S N H)
    {H' : Set (Label d)} (hsub : H' ⊆ H) : IsAdmissibleHierarchy p.S N H' :=
  ⟨⟨fun β hβ => hH.1.1 β (hsub hβ), fun S hS => (hH.1.2 S hS).subset
      (fun _ hβ => ⟨hsub hβ.1, hβ.2⟩)⟩,
    fun β hβ γ hγ => hH.2.1 β (hsub hβ) γ (hsub hγ),
    fun β hβ => hH.2.2.1 β (hsub hβ),
    fun k y => (encard_mono (show {β ∈ H' | β.generation = k ∧ β.center ∈ cube y (p.S.r k)} ⊆
      {β ∈ H | β.generation = k ∧ β.center ∈ cube y (p.S.r k)} from
      fun _ hβ => ⟨hsub hβ.1, hβ.2⟩)).trans (hH.2.2.2 k y)⟩

/-- A whole `H(3.6)` component meeting `U` has Euclidean diameter at most
`8 u_*` (Section 11). -/
theorem diameter_component_fill_le (hH : IsAdmissibleHierarchy p.S N H)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius))
    {x : Vec d} (hx : x ∈ fillBalls H 3.6)
    (hmeet : (connectedComponentIn (fillBalls H 3.6) x ∩ U).Nonempty) :
    let C := connectedComponentIn (fillBalls H 3.6) x
    ∀ y ∈ C, ∀ z ∈ C, vecEuclideanNorm (y - z) ≤ 8 * uStar H U := by
  intro C y hy z hz
  obtain ⟨β, hβ, _, hE⟩ :=
    enclosure_of_admissible hH (by norm_num : 0 < (3.6 : ℝ)) (by norm_num) hg hg' hgap hx
  have hp := expanded_radius_pos hH hβ
  have he : 3.6 * (1 + 3 * g) ≤ (4 : ℝ) := by linarith only [hg']
  have hR := mul_le_mul_of_nonneg_right he hp.le
  obtain ⟨w, hwC, hwU⟩ := hmeet
  have hwB : w ∈ eBall β.center (10 * (cRad d * β.radius)) := by
    have h := hE hwC
    exact h.trans_le (hR.trans (by linarith only [hp]))
  have hβU := expanded_radius_le_uStar hH hβ ⟨w, hwB, hwU⟩
  have hDiam := norm_sub_le_of_mem_eBall (hE hy) (hE hz)
  linarith only [hDiam, hR, hβU]

private theorem isOpen_fillBalls {a : ℝ} (H : Set (Label d)) : IsOpen (fillBalls H a) :=
  isOpen_biUnion fun β _ => isOpen_eBall β.center _

/-- A component of `H(10)` meeting a point at depth greater than `21 u_*`
has closure in `U` and Euclidean diameter at most `21 u_*`
(Section 11). The depth is expressed by containment of
the closed supremum-norm ball about the point. -/
theorem interior_component_ten (hH : IsAdmissibleHierarchy p.S N H)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius))
    {x : Vec d} (hx : x ∈ fillBalls H 10)
    (hxU : Metric.closedBall x (21 * uStar H U) ⊆ U) :
    let C := connectedComponentIn (fillBalls H 10) x
    closure C ⊆ U ∧ ∀ y ∈ C, ∀ z ∈ C, vecEuclideanNorm (y - z) ≤ 21 * uStar H U := by
  intro C
  let B (β : Label d) := eBall β.center (10 * (cRad d * β.radius))
  let H' := {β ∈ H | (B β ∩ U).Nonempty}
  let D := connectedComponentIn (fillBalls H' 10) x
  have hxu : x ∈ U := hxU (Metric.mem_closedBall_self
    (mul_nonneg (by norm_num) (uStar_nonneg hH)))
  have hx' : x ∈ fillBalls H' 10 := by
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨β, ⟨hβ, x, hxβ, hxu⟩, hxβ⟩
  have hH' : H' ⊆ H := fun _ hβ => hβ.1
  have hGap' : ∀ β ∈ H', ∀ γ ∈ H', β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius) :=
    fun β hβ γ hγ => hgap β hβ.1 γ hγ.1
  obtain ⟨β, hβ, _, hE⟩ := enclosure_of_admissible (isAdmissibleHierarchy_mono hH hH')
    (by norm_num : 0 < (10 : ℝ)) le_rfl hg hg' hGap' hx'
  have hu := expanded_radius_le_uStar hH hβ.1 hβ.2
  have hR : 10 * (1 + 3 * g) * (cRad d * β.radius) ≤ (21 / 2) * uStar H U := by
    have h0 : 10 * (1 + 3 * g) ≤ (21 / 2 : ℝ) := by linarith only [hg']
    exact (mul_le_mul_of_nonneg_right h0 (expanded_radius_pos hH hβ.1).le).trans
      (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hd : ∀ y ∈ D, ∀ z ∈ D, vecEuclideanNorm (y - z) ≤ 21 * uStar H U := by
    intro y hy z hz
    have h := norm_sub_le_of_mem_eBall (hE hy) (hE hz)
    linarith only [h, hR]
  have hm : x ∈ D := mem_connectedComponentIn hx'
  have hDU : closure D ⊆ U := by
    apply (closure_minimal _ Metric.isClosed_closedBall).trans hxU
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans (hd y hy x hm)
  let V := ⋃ β ∈ {β ∈ H | Disjoint (B β) D}, B β
  have hCover : fillBalls H 10 ⊆ D ∪ V := by
    intro y hy
    obtain ⟨β, hβ, hyB⟩ := mem_iUnion₂.mp hy
    by_cases hdisj : Disjoint (B β) D
    · exact Or.inr (mem_iUnion₂.mpr ⟨β, ⟨hβ, hdisj⟩, hyB⟩)
    · obtain ⟨z, hzB, hzD⟩ := not_disjoint_iff_nonempty_inter.mp hdisj
      have hβ' : β ∈ H' := ⟨hβ, z, hzB, hDU (subset_closure hzD)⟩
      have hb : B β ⊆ fillBalls H' 10 := fun _ hw => mem_iUnion₂.mpr ⟨β, hβ', hw⟩
      have hZ : D = connectedComponentIn (fillBalls H' 10) z := connectedComponentIn_eq hzD
      have hBD : B β ⊆ D := by
        rw [hZ]
        exact (isPreconnected_eBall β.center (mul_pos (by norm_num)
          (expanded_radius_pos hH hβ))).subset_connectedComponentIn hzB hb
      exact Or.inl (hBD hyB)
  have hC : C = D := by
    apply Subset.antisymm
    · refine connectedComponentIn_subset_of_open_separation
        ((isOpen_fillBalls H').connectedComponentIn) (isOpen_biUnion fun β _ => isOpen_eBall β.center _)
        ?_ hCover hx hm
      refine disjoint_left.mpr fun y hyD hyV => ?_
      obtain ⟨β, hβ, hyB⟩ := mem_iUnion₂.mp hyV
      exact disjoint_left.mp hβ.2 hyB hyD
    · exact connectedComponentIn_mono x (by
        intro y hy
        obtain ⟨β, hβ, hyB⟩ := mem_iUnion₂.mp hy
        exact mem_iUnion₂.mpr ⟨β, hH' hβ, hyB⟩)
  rw [hC]
  exact ⟨hDU, hd⟩

end IsotropicDrift.Foundations.ConstitutiveCore
