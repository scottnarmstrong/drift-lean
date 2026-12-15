/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
import all IsotropicDrift.Proofs.GaugeSens.MarkedClosure

/-!
# Graph node `e.mark`

Section 10: for a hierarchy `ℋ` admissible at stage `n` and a closed set `Σ`,
`Σ_{n+1} = Σ`, `Σ_k = Σ_{k+1} ∪ ⋃ {closedB_{12 r̂_β}(x_β) : k_β = k, closedB_{24 r̂_β}(x_β)
meets Σ_{k+1}}` for `k = n, …, 9`, and `F(Σ) = Σ_9`, or `F(Σ) = Σ` if `n < 9`.  As `ℋ` is
locally finite, `F(Σ)` is closed.

`Σ_k` is `markedClosureSteps H Σ n (n + 1 - k)` and `F(Σ)` is `markedClosure H n Σ`; the labels
entering the unions are `markedLabels`.
-/

public section

open Set PDE

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- **`e.mark`** (Section 10): the recursion for `Σ_k`, `F(Σ) = Σ_9`, `F(Σ) = Σ`
for `n < 9`, and `F(Σ)` is closed. -/
theorem graphNodeB_e_mark {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) {seed : Set (Vec d)} (hs : IsClosed seed) :
    markedClosureSteps H seed n (n + 1 - (n + 1)) = seed ∧
      (∀ k, 9 ≤ k → k ≤ n →
        markedClosureSteps H seed n (n + 1 - k) =
          markedClosureSteps H seed n (n + 1 - (k + 1)) ∪
            ⋃ β ∈ {β ∈ H | β.generation = k ∧
              (closedEBall β.center (24 * (cRad d * β.radius)) ∩
                markedClosureSteps H seed n (n + 1 - (k + 1))).Nonempty},
              closedEBall β.center (12 * (cRad d * β.radius))) ∧
      markedClosure H n seed = markedClosureSteps H seed n (n + 1 - 9) ∧
      (n < 9 → markedClosure H n seed = seed) ∧
      IsClosed (markedClosure H n seed) := by
  refine ⟨?_, fun k h9 hk => ?_, rfl, fun hn => ?_, ?_⟩
  · rw [Nat.sub_self]
    rfl
  · have e1 : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
    have e2 : n - (n + 1 - (k + 1)) = k := by omega
    rw [e1, markedClosureSteps, e2]
    congr 1
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, h9, true_and]
  · unfold markedClosure
    rw [show n + 1 - 9 = 0 by omega]
    rfl
  · exact isClosed_steps hH hs _

end IsotropicDrift.GraphNodesB

end
