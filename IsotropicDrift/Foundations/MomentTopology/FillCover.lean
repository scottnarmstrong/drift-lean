/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MomentTopology.FillBoundary
import IsotropicDrift.Foundations.GeomTopo.CoverGraph

/-! # The overlap graph of balls on `∂Σ̂` is connected (Section 14, fill boundaries)

"center the balls on the boundary of a maximal fill in `V` … the overlap graph is connected by (a)."

Only (a) enters: a connected set covered by finitely many open balls centered on it has a
connected overlap graph.  `frontier_fill_cover_graph_connected` is this for sup-balls and
`∂Σ̂`; `reflTransGen_of_preconnected_cover` (GeomTopo/CoverGraph) is the abstract step, and for
Euclidean balls `euclid_cover_graph_connected` applies verbatim to `isPreconnected_frontier_fill`.
-/

public section

open Set Metric

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- Balls `B_e(y)`, `y ∈ t`, covering `∂Σ̂` and each meeting it: any two centers are joined by a
chain of centers at consecutive sup-distance `< 2e`. -/
theorem frontier_fill_cover_graph_connected (hd : 2 ≤ d) {S : Set (Fin d → ℝ)} (hS : IsClosed S)
    (hSb : Bornology.IsBounded S) (hSc : IsConnected S) {e : ℝ} (t : Set (Fin d → ℝ))
    (hcov : frontier (fill S) ⊆ ⋃ y ∈ t, ball y e)
    (hmeet : ∀ y ∈ t, (frontier (fill S) ∩ ball y e).Nonempty) :
    ∀ a ∈ t, ∀ b ∈ t,
      Relation.ReflTransGen (fun a b => a ∈ t ∧ b ∈ t ∧ dist a b < 2 * e) a b := by
  refine reflTransGen_of_preconnected_cover (isPreconnected_frontier_fill hd hS hSb hSc) t
    (fun y => ball y e) (fun y _ => isOpen_ball) hcov hmeet _ ?_
  intro a _ b _ ⟨x, hxa, hxb⟩
  rw [mem_ball] at hxa hxb
  calc dist a b ≤ dist a x + dist x b := dist_triangle a x b
    _ < 2 * e := by rw [dist_comm a x] at *; linarith

end IsotropicDrift.Foundations
