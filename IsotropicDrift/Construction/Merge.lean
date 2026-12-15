/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls

/-!
# Minimal enclosing balls and merges (Section 13)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ## Minimal enclosing balls and merges (Section 13) -/

/-- `(c, r)` is a closed ball of least radius containing `E` (Section 13). -/
def IsMinEnclosingBall (E : Set (PDE.Vec d)) (q : PDE.Vec d × ℝ) : Prop :=
  E ⊆ closedEBall q.1 q.2 ∧ ∀ (c : PDE.Vec d) (r : ℝ), E ⊆ closedEBall c r → q.2 ≤ r

/-- A closed ball with a weight and an ancestry (Section 13). -/
structure MBall (d : ℕ) (ι : Type*) where
  center : PDE.Vec d
  radius : ℝ
  weight : ℕ
  ancestry : Set ι

namespace MBall

/-- The closed ball underlying a weighted ball. -/
def carrier {ι : Type*} (B : MBall d ι) : Set (PDE.Vec d) := closedEBall B.center B.radius

end MBall

section Merge

variable {ι : Type*}

/-- `B̄_u(x)` and `B̄_{u'}(x')` are joined at separation `D` if `|x - x'| ≤ D(u + u')` (Section 13). -/
def IsJoined (D : ℝ) (B B' : MBall d ι) : Prop :=
  PDE.vecEuclideanNorm (B.center - B'.center) ≤ D * (B.radius + B'.radius)

/-- The connected component of `B` in the joining graph on the family `F`. -/
def joinComponent (D : ℝ) (F : Set (MBall d ι)) (B : MBall d ι) : Set (MBall d ι) :=
  {B' | Relation.ReflTransGen (fun a b => b ∈ F ∧ IsJoined D a b) B B'}

/-- The total weight of `C` is greater than `W` (Section 13). -/
def IsOverCap (W : ℕ) (C : Set (MBall d ι)) : Prop :=
  ∃ s : Finset (MBall d ι), (↑s : Set (MBall d ι)) ⊆ C ∧ W < ∑ B ∈ s, B.weight

/-- `M` replaces the component `C`: the closed ball of least radius containing its balls, with the
total weight and the union of the ancestries (Section 13). -/
def IsMergedBall (C : Set (MBall d ι)) (M : MBall d ι) : Prop :=
  IsMinEnclosingBall (⋃ B ∈ C, B.carrier) (M.center, M.radius) ∧
    IsLUB {m : ℕ | ∃ s : Finset (MBall d ι), (↑s : Set (MBall d ι)) ⊆ C ∧
      m = ∑ B ∈ s, B.weight} M.weight ∧
    M.ancestry = ⋃ B ∈ C, B.ancestry

/-- One round of the merge at separation `D` and cap `W`: join, discard the components of total
weight greater than `W`, replace every other component with at least two balls by one ball, keep
the other balls (Section 13). -/
def IsMergeRound (D : ℝ) (W : ℕ) (F G : Set (MBall d ι)) : Prop :=
  (∀ B ∈ F, ¬ IsOverCap W (joinComponent D F B) → (joinComponent D F B).Nontrivial →
      ∃ M, IsMergedBall (joinComponent D F B) M) ∧
    G = {M | ∃ B ∈ F, ¬ IsOverCap W (joinComponent D F B) ∧
      ((joinComponent D F B = {B} ∧ M = B) ∨
        ((joinComponent D F B).Nontrivial ∧ IsMergedBall (joinComponent D F B) M))}

/-- `k` successive rounds. -/
def MergeRounds (D : ℝ) (W : ℕ) : ℕ → Set (MBall d ι) → Set (MBall d ι) → Prop
  | 0, F, G => G = F
  | k + 1, F, G => ∃ F₁, IsMergeRound D W F F₁ ∧ MergeRounds D W k F₁ G

/-- The balls of the family are isolated: no two distinct balls are joined. -/
def IsIsolated (D : ℝ) (F : Set (MBall d ι)) : Prop :=
  F.Pairwise fun a b => ¬ IsJoined D a b

-- NOTE: "repeats the following round until the retained balls are isolated" is read as: at
-- least one round (before it there are no "retained" balls), until the output is isolated.
/-- `G` is the merge of `F` at separation `D` and cap `W` (Section 13): the family obtained after at
least one round, once the retained balls are isolated. -/
def IsBallMerge (D : ℝ) (W : ℕ) (F G : Set (MBall d ι)) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ MergeRounds D W k F G ∧ IsIsolated D G

-- NOTE: the paper merges a *list*; here a family is a set of weighted balls, which keeps two
-- entries apart only if they differ. Disjoint nonempty ancestries (true in every merge of
-- `d.admission` once each input is tagged) make all entries, and all outputs, distinct.
/-- The hypotheses of the analysis of merges (Section 13): a locally finite list of closed balls
of radii at most `u` and weights at least one, whose entries have nonempty, pairwise disjoint
ancestries. -/
def IsMergeInput (u : ℝ) (F : Set (MBall d ι)) : Prop :=
  (∀ B ∈ F, 0 ≤ B.radius ∧ B.radius ≤ u ∧ 1 ≤ B.weight ∧ B.ancestry.Nonempty) ∧
    F.PairwiseDisjoint MBall.ancestry ∧
    ∀ E : Set (PDE.Vec d), Bornology.IsBounded E → {B ∈ F | (B.carrier ∩ E).Nonempty}.Finite

end Merge


end IsotropicDrift.Construction

end
