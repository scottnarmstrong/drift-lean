/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Saturated strips around retained cubes

The strip accounts for the face-modified coefficient and for every
component of `H(10)` that touches the strip inside the cube
(Section 11).
-/

public section

open Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)} {U Q : Set (Vec d)}

/-- The open strip around the frontier of a cube, before restricting it to the cube. -/
@[expose] def faceStrip (Q : Set (Vec d)) (s : ℝ) : Set (Vec d) :=
  ⋃ b ∈ frontier Q, Metric.ball b s

/-- Saturate an open strip by the components of the ten-radius balls which meet it. -/
@[expose] def saturateTen (H : Set (Label d)) (S : Set (Vec d)) : Set (Vec d) :=
  S ∪ ⋃ x ∈ fillBalls H 10 ∩ S, connectedComponentIn (fillBalls H 10) x

private theorem isOpen_fillBalls_ten (H : Set (Label d)) : IsOpen (fillBalls H 10) :=
  isOpen_biUnion fun β _ => isOpen_eBall β.center _

/-- The entire saturated strip is open. -/
theorem isOpen_saturateTen (hS : IsOpen Q) : IsOpen (saturateTen H Q) :=
  hS.union (isOpen_biUnion fun _ _ => (isOpen_fillBalls_ten H).connectedComponentIn)

private theorem comp_subset_saturateTen {x : Vec d} (hx : x ∈ fillBalls H 10)
    (hxS : x ∈ saturateTen H Q) :
    connectedComponentIn (fillBalls H 10) x ⊆ saturateTen H Q := by
  rcases hxS with h | h
  · exact fun y hy => Or.inr (mem_iUnion₂.mpr ⟨x, ⟨hx, h⟩, hy⟩)
  · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp h
    rw [← connectedComponentIn_eq hxz]
    exact fun y hy => Or.inr (mem_iUnion₂.mpr ⟨z, hz, hy⟩)

/-- The part of the strip enlarged by the ten-radius components lies within
one component diameter of the original strip, and all those components are
interior to the comparison window (Section 11). -/
theorem saturateTen_subset_faceStrip [Nonempty (Fin d)] (hH : IsAdmissibleHierarchy p.S N H)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius))
    {xU : Vec d} {LU l : ℝ} (hsz : 22 * uStar H (cube xU LU) < l)
    (hQU : Q ⊆ cube xU LU)
    (hdepth : ∀ q ∈ Q, ∀ b ∈ frontier (cube xU LU), 2 * l ≤ dist q b)
    {s : ℝ} :
    let U := cube xU LU
    let E := saturateTen H (Q ∩ faceStrip Q s)
    E ⊆ U ∩ faceStrip Q (s + 21 * uStar H U) ∧
    ∀ x ∈ E, x ∈ fillBalls H 10 →
      closure (connectedComponentIn (fillBalls H 10) x) ⊆ U ∧
      connectedComponentIn (fillBalls H 10) x ⊆ E := by
  intro U E
  have hu : 0 ≤ uStar H U := uStar_nonneg hH
  have hne : U ≠ univ := by
    intro h
    let i := Classical.choice (inferInstance : Nonempty (Fin d))
    have hm : (fun j => xU j + LU / 2) ∈ U := h.symm ▸ mem_univ _
    exact (lt_irrefl _) (mem_univ_pi.mp hm i).2
  have hlocal {x : Vec d} (hx : x ∈ Q) (hHx : x ∈ fillBalls H 10) :=
    interior_component_ten hH hg hg' hgap hHx
      (closedBall_subset_of_lt_dist_frontier (hQU hx) hne
        (fun b hb => (show 21 * uStar H U < 2 * l by linarith only [hu, hsz]).trans_le
          (hdepth x hx b hb)))
  constructor
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx.2
      refine ⟨hQU hx.1, mem_iUnion₂.mpr ⟨b, hb, ?_⟩⟩
      exact (Metric.mem_ball.mp hxb).trans_le (le_add_of_nonneg_right (by positivity))
    · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
      obtain ⟨hc, hd⟩ := hlocal hz.2.1 hz.1
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp hz.2.2
      refine ⟨hc (subset_closure hxz), mem_iUnion₂.mpr ⟨b, hb, ?_⟩⟩
      have hxz' : dist x z ≤ 21 * uStar H U :=
        (dist_eq_norm _ _).trans_le ((norm_le_vecEuclideanNorm _).trans
          (hd x hxz z (mem_connectedComponentIn hz.1)))
      exact Metric.mem_ball.mpr (by linarith only [dist_triangle x z b, hxz', Metric.mem_ball.mp hzb])
  · intro x hx hHx
    refine ⟨?_, comp_subset_saturateTen hHx hx⟩
    rcases hx with hx | hx
    · exact (hlocal hx.1 hHx).1
    · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
      rw [← connectedComponentIn_eq hxz]
      exact (hlocal hz.2.1 hz.1).1

/-- A component meeting the complement of the saturated strip stays wholly
within that complement (Section 11). This concerns positive strip widths. -/
theorem comp_subset_cube_sdiff_saturateTen {c : Vec d} {l s : ℝ} (hs : 0 < s) {x : Vec d}
    (hx : x ∈ cube c l \ saturateTen H (cube c l ∩ faceStrip (cube c l) s))
    (hHx : x ∈ fillBalls H 10) :
    connectedComponentIn (fillBalls H 10) x ⊆
      cube c l \ saturateTen H (cube c l ∩ faceStrip (cube c l) s) := by
  let Q := cube c l
  let S := saturateTen H (Q ∩ faceStrip Q s)
  let C := connectedComponentIn (fillBalls H 10) x
  have hQ : IsOpen Q := PoincareForms.isOpen_cube c l
  have hC : IsOpen C := (isOpen_fillBalls_ten H).connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hHx
  have hCS : Disjoint C S := by
    refine disjoint_left.mpr fun y hyC hyS => hx.2 ?_
    have hyH := connectedComponentIn_subset _ _ hyC
    have he := connectedComponentIn_eq hyC
    exact comp_subset_saturateTen hyH hyS (he ▸ hxC)
  have hCf : Disjoint C (frontier Q) := by
    refine disjoint_left.mpr fun b hbC hbF => ?_
    have hbcl : b ∈ closure Q := frontier_subset_closure hbF
    obtain ⟨y, hy, hyQ⟩ := mem_closure_iff_nhds.1 hbcl (C ∩ Metric.ball b s)
      ((hC.inter Metric.isOpen_ball).mem_nhds ⟨hbC, Metric.mem_ball_self hs⟩)
    exact disjoint_left.mp hCS hy.1 (Or.inl ⟨hyQ, mem_iUnion₂.mpr ⟨b, hbF, hy.2⟩⟩)
  have hCQ : C ⊆ Q := by
    apply isPreconnected_connectedComponentIn.subset_left_of_subset_union hQ
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
    · intro y hy
      by_cases hyQ : y ∈ Q
      · exact Or.inl hyQ
      · refine Or.inr fun hycl => disjoint_left.mp hCf hy ?_
        rw [frontier, hQ.interior_eq]
        exact ⟨hycl, hyQ⟩
    · exact ⟨x, hxC, hx.1⟩
  exact fun y hy => ⟨hCQ hy, fun hyS => disjoint_left.mp hCS hy hyS⟩

end IsotropicDrift.Foundations.ConstitutiveCore
