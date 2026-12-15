/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
public import IsotropicDrift.Construction.LabelCount

/-!
# Holes, the old obstacle and auxiliary lists: `d.bigobstacle`, `l.closure` (Section 7)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ## Holes and the old obstacle: Definition `d.bigobstacle` (Section 7) -/

/-- The components of the union of a ball family, each paired with the ball of a root contained
in it. For the attached unions of the paper there is exactly one root per component
(`d.attached`(ii)). -/
def rootedComponents (Bs : Set (LBall d)) : Set (Hole d) :=
  {D | D.carrier ∈ components (ballsUnion Bs) ∧
    ∃ R : LBall d, IsRootIn Bs D.carrier R ∧ D.rootCenter = R.center ∧ D.rootRadius = R.radius}

/-- `k` is the root generation of the component `D` (Section 7; used at Section 11). -/
def HasRootGeneration (Bs : Set (LBall d)) (D : Hole d) (k : ℕ) : Prop :=
  ∃ R : LBall d, IsRootIn Bs D.carrier R ∧ D.rootCenter = R.center ∧ D.rootRadius = R.radius ∧
    R.label.generation = k

/-- The holes `𝒟(ℋ)` with their root balls: the components of `K^{(2.50)}` on
`(x_β, 1.2 r̂_β)` (Section 7). -/
def holeSet (H : Set (Label d)) : Set (Hole d) :=
  rootedComponents (obstacleBalls 2.50 (holeList H))

/-- The old obstacle `𝒦(ℋ) = K^{(2.50)}` on `(x_β, r̃_β)` (Section 7). -/
def oldObstacleSet (H : Set (Label d)) : Set (PDE.Vec d) := fixedObstacle 2.50 (nominalList H)

/-- The components of the old obstacle with their root balls (Section 11). -/
def oldComponents (H : Set (Label d)) : Set (Hole d) :=
  rootedComponents (obstacleBalls 2.50 (nominalList H))

/-! ## Auxiliary lists: Lemma `l.closure` (Section 7) -/

/-- `Φ_ε`: the composition of the reflections in the hyperplanes `x_i = y_i + ε_i h/2`,
`ε_i ≠ 0` (Section 7). -/
def reflectPoint (y : PDE.Vec d) (h : ℝ) (ε : Fin d → SignType) (x : PDE.Vec d) : PDE.Vec d :=
  fun i => if ε i = 0 then x i else 2 * y i + (ε i : ℝ) * h - x i

/-- The reflected labels `(Φ_ε x_β, r̃_β, k_β)`, `β ∈ ℋ_Q`, `ε ∈ {-1,0,1}^d` (Section 7). -/
def reflectedLabels (y : PDE.Vec d) (h : ℝ) (HQ : Set (Label d)) : Set (Label d) :=
  ⋃ ε : Fin d → SignType, mapLabel (reflectPoint y h ε) '' HQ

/-- The reflected list `𝓛^refl`, with members `(Φ_ε z_β, ρ_β)` (Section 7). -/
def reflectedList (y : PDE.Vec d) (h : ℝ) (L : Set (LBall d)) : Set (LBall d) :=
  ⋃ ε : Fin d → SignType, mapBall (reflectPoint y h ε) '' L

/-- The premises of `l.closure` on `ℋ_Q` (Section 7). -/
def ForClosureLists (d : ℕ)
    (Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → ℕ → PDE.Vec d → ℝ →
      Set (Label d) → Prop) : Prop :=
  ForHierarchyScales d fun K α S => ∀ (n : ℕ) (H : Set (Label d)),
    IsAdmissibleHierarchy S n H → ∀ (y : PDE.Vec d) (h : ℝ), 0 < h → ∀ HQ ⊆ H,
    (∀ β ∈ HQ, eBall β.center (K.rSep * β.radius) ⊆ cube y h) → LabelCountFive S HQ →
    Ψ K α S n y h HQ


end IsotropicDrift.Construction

end
