/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
public import IsotropicDrift.Construction.Merge
public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Construction.Quotient
public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.State

/-!
# The geometry interface read by the later sections

Geometry read by Sections 8, 11 and 13, including the holes, the removed sets, and the
quotient distances. `V_ext` is the open complement of the closed old obstacle.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The holes `𝒟(ℋ)` (Section 7). -/
def holes (_p : ConstructionParams d) (H : Set (Label d)) : Set (Hole d) := holeSet H

/-- The increasing removed set `𝒰_n` (Section 7). -/
noncomputable def removedSet (_p : ConstructionParams d) (n : ℕ) (H : Set (Label d)) :
    Set (PDE.Vec d) :=
  ballsUnion (removedBalls H n)

/-- `𝒱^new_{n+1} = 𝒲_6` (Section 7). -/
noncomputable def newRemoved (_p : ConstructionParams d) (n : ℕ) (H : Set (Label d)) :
    Set (PDE.Vec d) :=
  wSet n H 6

/-- The old obstacle `𝒦(ℋ)` (Section 7). -/
def oldObstacle (_p : ConstructionParams d) (H : Set (Label d)) : Set (PDE.Vec d) :=
  oldObstacleSet H

-- NOTE: `V_ext` is the complement of the closed old obstacle (an open set).
/-- `V_ext`: the complement of the closed old obstacle `K = closure 𝒦(ℋ)` (Section 11). -/
def Vext (p : ConstructionParams d) (H : Set (Label d)) : Set (PDE.Vec d) :=
  (closure (oldObstacle p H))ᶜ

/-- The quotient distance for the closed balls `B̄_{θ r̃_β}(x_β)`, `β ∈ ℋ`. The factor `θ`
multiplies the nominal radius `r̃_β` (Section 9). For the balls `B̄_{4 r̂_β}(x_β)` in
Section 11 and Section 13, use `distN` with factor `4 * cRad d`. -/
noncomputable def quotientDist (_p : ConstructionParams d) (H : Set (Label d)) (θ : ℝ) :
    PDE.Vec d → PDE.Vec d → ℝ :=
  quotientDistBalls ((fun β : Label d => (β.center, θ * β.radius)) '' H)


/-- The stage quotient distance `dist_n` collapsing the balls `B̄_{4 r̂_β}(x_β)` (Section 13). -/
noncomputable def distN (p : ConstructionParams d) (H : Set (Label d)) :
    PDE.Vec d → PDE.Vec d → ℝ :=
  quotientDist p H (4 * cRad d)

/-! ### Fields read by Sections 8, 11 and 13 (balls with generations, root generation) -/

/-- The coordinates of a labelled ball as a label. The radius is the actual ball radius and
the generation is inherited from the assigned label. -/
def LBall.toLabel (B : LBall d) : Label d := ⟨B.center, B.radius, B.label.generation⟩

/-- The balls (centre, radius `b`, generation) of `𝒲_i`, `0 ≤ i ≤ 7`, built on `ℋ` at stage `n`
(for `ℋ_{n+1}`; p.enlargement, Section 7).
The `radius` field stores the actual ball radius `b`. Use it directly when taking ball unions. -/
noncomputable def dilatedBalls (_p : ConstructionParams d) (n : ℕ) (H : Set (Label d))
    (i : Fin 8) : Set (Label d) :=
  LBall.toLabel '' wBalls n H i

/-- The retained balls, with their generations, of the fixed obstacle `K^{(t)}(𝓛)`.
The `radius` field stores the actual ball radius `b`. Use it directly when taking ball unions. -/
def retainedLabels (t : ℝ) (L : Set (LBall d)) : Set (Label d) :=
  LBall.toLabel '' obstacleBalls t L

/-- The retained balls of the old obstacle `𝒦(ℋ) = K^{(2.50)}((x_β, r̃_β)_β)`.
The `radius` field stores the actual ball radius `b`. Use it directly when taking ball unions. -/
def oldBalls (_p : ConstructionParams d) (H : Set (Label d)) : Set (Label d) :=
  retainedLabels 2.50 (nominalList H)

/-- The retained balls of `K^{(2.50)}((x_β, 1.2 r̂_β)_β)`, whose components are the holes.
The `radius` field stores the actual ball radius `b`. Use it directly when taking ball unions. -/
def holeBalls (_p : ConstructionParams d) (H : Set (Label d)) : Set (Label d) :=
  retainedLabels 2.50 (holeList H)

open scoped Classical in
/-- The root generation `k_D` of a hole `D` (Section 7): the least generation of a root ball of `D`
among the retained balls of the holes. For a hole of `𝒟(ℋ)` the root ball is unique and so is its
generation (`holeGen_spec`). -/
noncomputable def holeRootGen (H : Set (Label d)) (D : Hole d) : ℕ :=
  sInf {k | HasRootGeneration (obstacleBalls 2.50 (holeList H)) D k}

/-- The root generation (Section 7) in the construction-parameter interface. -/
noncomputable def holeGen (_p : ConstructionParams d) (H : Set (Label d)) (D : Hole d) : ℕ :=
  holeRootGen H D

end IsotropicDrift.Construction

end
