/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import Mathlib.Topology.Connected.Basic

/-!
# Attached unions: Definition `d.attached` (Section 7)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ## Attached unions: Definition `d.attached` (Section 7) -/

-- NOTE: `d.attached` (Section 7) defines the *predicate* "attached union" on a labelled
-- ball family. It is formalized as `IsAttachedUnion`.
/-- `W_{>k}`: the union of the balls of generation larger than `k` (Section 7). -/
def higherUnion (Bs : Set (LBall d)) (k : ℕ) : Set (PDE.Vec d) :=
  ballsUnion {B ∈ Bs | k < B.label.generation}

/-- `B` is a root of the family `Bs`: `B_{2.4 b}(p) ∩ W_{>k} = ∅` (Section 7). -/
def IsRootBall (Bs : Set (LBall d)) (B : LBall d) : Prop :=
  eBall B.center (2.4 * B.radius) ∩ higherUnion Bs B.label.generation = ∅

/-- `B` is attached in `Bs` with offset `ϑ`, parents `P` and direction `u`
(Section 7). -/
def IsAttachedVia (ϑ : ℝ) (Bs : Set (LBall d)) (B : LBall d) (P : Set (LBall d))
    (u : PDE.Vec d) : Prop :=
  P.Nonempty ∧ (∀ j ∈ P, j ∈ Bs ∧ B.label.generation < j.label.generation) ∧
    PDE.vecEuclideanNorm u = 1 ∧
    eBall B.center (2 * B.radius) ∩ higherUnion Bs B.label.generation =
      eBall B.center (2 * B.radius) ∩ ballsUnion P ∧
    ∀ j ∈ P,
      PDE.vecEuclideanNorm (B.center - j.center) ≤ j.radius + ϑ * B.radius ∧
      PDE.vecEuclideanNorm (B.center - j.center) / Real.sqrt (2 * ((d : ℝ) + 1)) ≤
        PDE.vecDot (B.center - j.center) u ∧
      eBall (B.center - (1 / 2 * B.radius) • u) (B.radius / (7 * Real.sqrt d)) ⊆ j.ball

/-- Clause (i) of `d.attached`: each ball is a root or attached (Section 7). -/
def AttachedClauseI (ϑ : ℝ) (Bs : Set (LBall d)) : Prop :=
  ∀ B ∈ Bs, IsRootBall Bs B ∨ ∃ (P : Set (LBall d)) (u : PDE.Vec d), IsAttachedVia ϑ Bs B P u

/-- The connected components of a set. -/
def components (W : Set (PDE.Vec d)) : Set (Set (PDE.Vec d)) := connectedComponentIn W '' W

/-- `R` is a root of the family lying in `D`. -/
def IsRootIn (Bs : Set (LBall d)) (D : Set (PDE.Vec d)) (R : LBall d) : Prop :=
  R ∈ Bs ∧ IsRootBall Bs R ∧ R.ball ⊆ D

/-- Clause (ii) of `d.attached` (Section 7): each component contains exactly one root
`B_{r_D}(x_D)` and lies in `B_{(1+10√g) r_D}(x_D)`; distinct components are at distance at least
`1.2 min{r_D, r_D'}`. -/
def AttachedClauseII {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (Bs : Set (LBall d)) : Prop :=
  (∀ D ∈ components (ballsUnion Bs), (∃! R : LBall d, IsRootIn Bs D R) ∧
      ∀ R : LBall d, IsRootIn Bs D R →
        D ⊆ eBall R.center ((1 + 10 * Real.sqrt (gHole S)) * R.radius)) ∧
    ∀ D ∈ components (ballsUnion Bs), ∀ D' ∈ components (ballsUnion Bs), D ≠ D' →
      ∀ R R' : LBall d, IsRootIn Bs D R → IsRootIn Bs D' R' → ∀ x ∈ D, ∀ y ∈ D',
        1.2 * min R.radius R'.radius ≤ PDE.vecEuclideanNorm (x - y)

/-- `Bs` is the ball family of an attached union on `ℋ` with offset `ϑ`; the attached union is
`ballsUnion Bs` (Definition `d.attached`, Section 7). The source's premises (`ℋ` admissible,
`0 ≤ ϑ ≤ ϑ_d`) are hypotheses of the statements that use it. -/
def IsAttachedUnion {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (H : Set (Label d)) (ϑ : ℝ) (Bs : Set (LBall d)) : Prop :=
  IsRescaledList H (2 * cRad d * cAttach d) Bs ∧ AttachedClauseI ϑ Bs ∧ AttachedClauseII S Bs


end IsotropicDrift.Construction

end
