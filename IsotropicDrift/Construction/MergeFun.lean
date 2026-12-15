/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Merge

/-!
# The merge as a function (Section 13, Definition `d.admission`(i))

The merge is stated as the relation `IsBallMerge`. The repair of Section 13 composes merges
(cores, candidates, groups), so the output is also needed as a set-valued function. It is defined
by the same rounds (`mergeRoundSet`, the set-builder of `IsMergeRound`) and the first round count
at which the retained balls are isolated; no choice is made. That it satisfies this relation is
`mergeOutput_isBallMerge`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {ι : Type*}

/-- One round of the merge at separation `D` and cap `W` as a set: the balls of the components of
total weight at most `W`, each component with at least two balls replaced by its enclosing ball
(Section 13; the right-hand side of `IsMergeRound`). -/
def mergeRoundSet (D : ℝ) (W : ℕ) (F : Set (MBall d ι)) : Set (MBall d ι) :=
  {M | ∃ B ∈ F, ¬ IsOverCap W (joinComponent D F B) ∧
    ((joinComponent D F B = {B} ∧ M = B) ∨
      ((joinComponent D F B).Nontrivial ∧ IsMergedBall (joinComponent D F B) M))}

/-- The balls retained after `j` rounds. -/
def mergeRoundsFn (D : ℝ) (W : ℕ) (F : Set (MBall d ι)) : ℕ → Set (MBall d ι)
  | 0 => F
  | j + 1 => mergeRoundSet D W (mergeRoundsFn D W F j)

/-- The output of the merge at separation `D` and cap `W`: the balls retained when, after at least
one round, they are first isolated ("repeats the following round until the retained balls are
isolated", Section 13). That a round count exists is `ballMerge_rounds`. -/
noncomputable def mergeOutput (D : ℝ) (W : ℕ) (F : Set (MBall d ι)) : Set (MBall d ι) :=
  mergeRoundsFn D W F (sInf {j : ℕ | 1 ≤ j ∧ IsIsolated D (mergeRoundsFn D W F j)})

end IsotropicDrift.Construction

end
