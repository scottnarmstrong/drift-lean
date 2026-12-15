/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MomentTopology.FillNest
import IsotropicDrift.Foundations.MomentTopology.Unicoherence

/-! # The boundary of a fill is connected (Section 14 (a))

"(a) `∂Σ̂` is connected: `Σ̂` and `closure(ℝ^d ∖ Σ̂) ∪ {∞}` are connected subcomplexes of a cell
structure on `S^d` …, with union `S^d` and intersection `∂Σ̂`; apply the reduced Mayer–Vietoris
sequence and `H_1(S^d) = 0`."

**Substitute used here (no Mayer–Vietoris, no cell structure):** unicoherence of `ℝ^d`
(`isPreconnected_inter_of_union_eq_univ`, proved from the lifting property of the covering
`ℝ → ℝ/ℤ`).  `Σ̂` and `closure (fillOuter Σ)` are closed and connected (the latter because
`fillOuter Σ` is the unique unbounded component, `d ≥ 2`), their union is `ℝ^d` and their
intersection is `frontier Σ̂`.
-/

public section

open Set

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- **(a)** The boundary of the fill of a compact connected set is connected (`d ≥ 2`). -/
theorem isPreconnected_frontier_fill (hd : 2 ≤ d) {S : Set (Fin d → ℝ)} (hS : IsClosed S)
    (hSb : Bornology.IsBounded S) (hSc : IsConnected S) : IsPreconnected (frontier (fill S)) := by
  have hA := isClosed_fill hS
  have hconn := (isPreconnected_fillOuter hd hSb).closure
  have key := isPreconnected_inter_of_union_eq_univ hA isClosed_closure
    (isPreconnected_fill hd hS hSc) hconn (by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ fill S
      · exact Or.inl hx
      · exact Or.inr (subset_closure (not_not.mp hx)))
  have : fill S ∩ closure (fillOuter S) = frontier (fill S) := by
    rw [frontier_eq_closure_inter_closure, hA.closure_eq]
    simp [fill]
  rwa [this] at key

end IsotropicDrift.Foundations
