/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.PoissonCutoff
public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
public import IsotropicDrift.Foundations.ConstitutiveCore.StripGeometry

/-!
# Interior regions for the affine comparison

The saturated window of depth at least `l` contains every retained cube,
and the union of those cubes covers the concentric smaller cube almost
everywhere (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}

/-- A nonzero-dimensional open cube is a proper subset of the ambient space. -/
theorem constitutive_cube_ne_univ (hd : 0 < d) (c : Vec d) (L : ℝ) :
    cube c L ≠ univ := by
  intro h
  let i : Fin d := ⟨0, hd⟩
  have hm : (fun j => c j + L / 2) ∈ cube c L := h.symm ▸ mem_univ _
  exact (lt_irrefl _) (mem_univ_pi.mp hm i).2

/-- All ten-radius components meeting the depth-`l` region lie entirely
in the comparison cube. The region with those components added is measurable
and saturated (Section 11). -/
theorem saturateTen_interior (hH : IsAdmissibleHierarchy p.S N H)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius))
    {c : Vec d} {L l : ℝ} (hU' : cube c L ≠ univ)
    (hu : 22 * uStar H (cube c L) < l) :
    let U := cube c L
    let B := {x ∈ U | l ≤ Metric.infDist x (frontier U)}
    let E := saturateTen H B
    MeasurableSet B ∧ MeasurableSet E ∧ B ⊆ E ∧ E ⊆ U ∧
      ∀ x ∈ E, x ∈ fillBalls H 10 →
        closure (connectedComponentIn (fillBalls H 10) x) ⊆ U ∧
        connectedComponentIn (fillBalls H 10) x ⊆ E := by
  intro U B E
  have hU : IsOpen U := PoincareForms.isOpen_cube c L
  have hB : MeasurableSet B := hU.measurableSet.inter
    (isClosed_le continuous_const (Metric.continuous_infDist_pt _)).measurableSet
  have ho : IsOpen (fillBalls H 10) := isOpen_biUnion fun β _ => isOpen_eBall β.center _
  have hB₀ : B ⊆ U := fun _ h => h.1
  have hBE : B ⊆ E := subset_union_left
  have hclose {x : Vec d} (hx : x ∈ B) (hHx : x ∈ fillBalls H 10) :
      closure (connectedComponentIn (fillBalls H 10) x) ⊆ U := by
    refine (interior_component_ten hH hg hg' hgap hHx ?_).1
    apply closedBall_subset_of_lt_dist_frontier hx.1 hU'
    intro y hy
    refine (show 21 * uStar H U < l by linarith only [hu, uStar_nonneg (U := U) hH]).trans_le ?_
    exact hx.2.trans (Metric.infDist_le_dist_of_mem hy)
  have hEU : E ⊆ U := by
    intro x hx
    rcases hx with hx | hx
    · exact hB₀ hx
    · obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp hx
      exact hclose hy.2 hy.1 (subset_closure hx)
  refine ⟨hB, hB.union (isOpen_biUnion fun _ _ => ho.connectedComponentIn).measurableSet,
    hBE, hEU, ?_⟩
  intro x hx hHx
  rcases hx with hx | hx
  · exact ⟨hclose hx hHx, fun y hy => Or.inr (mem_iUnion₂.mpr ⟨x, ⟨hHx, hx⟩, hy⟩)⟩
  · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
    rw [← connectedComponentIn_eq hxz]
    exact ⟨hclose hz.2 hz.1, fun y hy => Or.inr (mem_iUnion₂.mpr ⟨z, hz, hy⟩)⟩

/-- The distance from the smaller concentric cube to the frontier is
at least `H'/8` (Section 11). -/
theorem infDist_frontier_ge_inner_cube (hd : 0 < d) (c : Vec d) {H' : ℝ} (hH' : 0 < H')
    {x : Vec d} (hx : x ∈ cube c (7 / 4 * H')) :
    H' / 8 ≤ Metric.infDist x (frontier (cube c (2 * H'))) := by
  have hxU : x ∈ cube c (2 * H') := by
    apply mem_univ_pi.mpr
    intro i
    obtain ⟨ha, hb⟩ := mem_univ_pi.mp hx i
    exact ⟨by linarith only [ha, hH'], by linarith only [hb, hH']⟩
  obtain ⟨y, hy, _⟩ := exists_mem_frontier_infDist_compl_eq_dist hxU
    (constitutive_cube_ne_univ hd c (2 * H'))
  apply (Metric.le_infDist ⟨y, hy⟩).mpr
  intro b hb
  obtain ⟨i, hi | hi⟩ := exists_coordinate_of_mem_frontier_cube (by positivity) hb
  all_goals
    have hd := dist_le_pi_dist x b i
    rw [Real.dist_eq, hi] at hd
    apply le_trans _ hd
    obtain ⟨ha, hb'⟩ := mem_univ_pi.mp hx i
  · exact (show H' / 8 ≤ x i - (c i - 2 * H' / 2) by linarith only [ha]).trans (le_abs_self _)
  · exact (show H' / 8 ≤ -(x i - (c i + 2 * H' / 2)) by linarith only [hb']).trans (neg_le_abs _)

end IsotropicDrift.Foundations.ConstitutiveCore
