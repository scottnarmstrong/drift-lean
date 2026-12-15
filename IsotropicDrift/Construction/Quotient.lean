/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The quotient distance: Lemma `l.quotient` (Section 7), definitions
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ## The quotient distance: Lemma `l.quotient` (Section 7) -/

/-- A family of closed balls `(center, radius)` is locally finite (Section 7). -/
def IsLocallyFiniteBalls (F : Set (PDE.Vec d × ℝ)) : Prop :=
  ∀ E : Set (PDE.Vec d), Bornology.IsBounded E →
    {B ∈ F | (closedEBall B.1 B.2 ∩ E).Nonempty}.Finite

/-- A polygonal path from `x` to `y`: its list of vertices `y_0 = x, …, y_m = y` (Section 7). -/
def IsPolygonPath (x y : PDE.Vec d) (P : List (PDE.Vec d)) : Prop :=
  P.head? = some x ∧ P.getLast? = some y

/-- The steps `(y_{i-1}, y_i)` of a polygonal path. -/
def pathSteps (P : List (PDE.Vec d)) : List (PDE.Vec d × PDE.Vec d) := P.zip P.tail

open scoped Classical in
/-- The paid length: the sum of `|y_i - y_{i-1}|` over the steps whose two ends do not lie in a
common ball of `F` (Section 7). -/
noncomputable def paidLength (F : Set (PDE.Vec d × ℝ)) (P : List (PDE.Vec d)) : ℝ :=
  ((pathSteps P).map fun s =>
    if ∃ B ∈ F, s.1 ∈ closedEBall B.1 B.2 ∧ s.2 ∈ closedEBall B.1 B.2 then 0
    else PDE.vecEuclideanNorm (s.2 - s.1)).sum

/-- The quotient distance `dist_F(x, y)`: the infimum of the paid lengths of the polygonal paths
from `x` to `y` (Section 7). The set is nonempty (the one-step path) and bounded below by `0`. -/
noncomputable def quotientDistBalls (F : Set (PDE.Vec d × ℝ)) (x y : PDE.Vec d) : ℝ :=
  sInf (paidLength F '' {P | IsPolygonPath x y P})

/-- `dist_F(x, G) = inf_{y ∈ G} dist_F(x, y)` (Section 7), valued in `[0, ∞]`, so that
`dist_F(x, ∅) = ∞` (Section 7). -/
noncomputable def quotientDistSet (F : Set (PDE.Vec d × ℝ)) (G : Set (PDE.Vec d))
    (x : PDE.Vec d) : ℝ≥0∞ :=
  ⨅ y ∈ G, ENNReal.ofReal (quotientDistBalls F x y)

/-- The distance to a singleton is the point-to-point quotient distance (Section 7). -/
theorem quotientDistSet_singleton (F : Set (PDE.Vec d × ℝ)) (x y : PDE.Vec d) :
    quotientDistSet F {y} x = ENNReal.ofReal (quotientDistBalls F x y) := by
  simp only [quotientDistSet, iInf_singleton]

/-- The closed balls of a list. -/
def ballsOfList (L : Set (LBall d)) : Set (PDE.Vec d × ℝ) :=
  (fun c : LBall d => (c.center, c.radius)) '' L

/-- The polygonal path lies in `W`: its vertices and its segments (Section 7). -/
def IsPathIn (W : Set (PDE.Vec d)) (P : List (PDE.Vec d)) : Prop :=
  (∀ v ∈ P, v ∈ W) ∧ ∀ s ∈ pathSteps P, segment ℝ s.1 s.2 ⊆ W

/-- `b_W`: the supremum of the radii of the balls of `F` meeting `W`, `0` if there is none
(Section 7). -/
noncomputable def meetingRadius (F : Set (PDE.Vec d × ℝ)) (W : Set (PDE.Vec d)) : ℝ≥0∞ :=
  ⨆ B ∈ F, ⨆ (_ : (closedEBall B.1 B.2 ∩ W).Nonempty), ENNReal.ofReal B.2

/-- The data of the Borel clause of `l.quotient`(c): `x`, the center and radius of a closed ball
`G`, and the family `F` of the closed balls of a rescaled list with `b_W ≤ σ'/10`. -/
def IsQuotientData {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (n : ℕ)
    (A σ' : ℝ) (q : PDE.Vec d × PDE.Vec d × ℝ × Set (PDE.Vec d × ℝ)) : Prop :=
  0 ≤ q.2.2.1 ∧
    (∃ (H : Set (Label d)) (L : Set (LBall d)), IsAdmissibleHierarchy S n H ∧
      IsRescaledList H A L ∧ q.2.2.2 = ballsOfList L) ∧
    meetingRadius q.2.2.2 (closedEBall q.1 (2 * σ')) ≤ ENNReal.ofReal (σ' / 10)


end IsotropicDrift.Construction

end
