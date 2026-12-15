/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Attached
public import IsotropicDrift.Construction.Quotient

/-!
# Orthogonal insertion and fixed obstacles: Proposition `p.fixed` (Section 7)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ## Orthogonal insertion and fixed obstacles: Proposition `p.fixed` (Section 7) -/

/-- A retained ball with its parents `J` (empty in case (ii) of the construction). -/
structure Retained (d : ℕ) where
  ball : LBall d
  parents : Finset (LBall d)

/-- `S_J = ∂U ∩ ⋂_{B ∈ J} ∂B` (Section 7). -/
def sphereStratum (U : Set (PDE.Vec d)) (J : Finset (LBall d)) : Set (PDE.Vec d) :=
  frontier U ∩ ⋂ B ∈ J, frontier B.ball

/-- `J` is a set of `m = |J| ≤ d` retained higher balls with `dist(z, S_J) < 12^m ρ`
(Section 7). -/
def IsAdmissibleStratum (higher : Set (LBall d)) (z : PDE.Vec d) (ρ : ℝ)
    (J : Finset (LBall d)) : Prop :=
  J.card ≤ d ∧ (↑J : Set (LBall d)) ⊆ higher ∧
    ∃ q ∈ sphereStratum (ballsUnion higher) J,
      PDE.vecEuclideanNorm (q - z) < 12 ^ J.card * ρ

/-- The rule for one member `c = (z, ρ)` against the retained higher balls (Section 7): `Q` is a
ball retained for `c`. Case (i), `B_{tρ}(z) ⊆ U`, retains nothing; case (ii), `dist(z, U) ≥ 6ρ`,
retains `B_{tρ}(z)`; case (iii) retains `B_{(12^m+3)ρ}(p)` with parents `J`, where `m = |J|` is
largest and `p` is a nearest point of `S_J` to `z`. The relation lists every ball the rule
permits; uniqueness is `insertion_outcome_existsUnique`. -/
def IsInsertionOutcome (t : ℝ) (higher : Set (LBall d)) (c : LBall d) (Q : Retained d) : Prop :=
  Q.ball.label = c.label ∧ ¬ eBall c.center (t * c.radius) ⊆ ballsUnion higher ∧
    (((∀ y ∈ ballsUnion higher, 6 * c.radius ≤ PDE.vecEuclideanNorm (c.center - y)) ∧
        Q = ⟨c.dilate t, ∅⟩) ∨
      ((∃ y ∈ ballsUnion higher, PDE.vecEuclideanNorm (c.center - y) < 6 * c.radius) ∧
        IsAdmissibleStratum higher c.center c.radius Q.parents ∧
        (∀ J : Finset (LBall d), IsAdmissibleStratum higher c.center c.radius J →
          J.card ≤ Q.parents.card) ∧
        Q.ball.center ∈ sphereStratum (ballsUnion higher) Q.parents ∧
        (∀ q ∈ sphereStratum (ballsUnion higher) Q.parents,
          PDE.vecEuclideanNorm (Q.ball.center - c.center) ≤
            PDE.vecEuclideanNorm (q - c.center)) ∧
        Q.ball.radius = (12 ^ Q.parents.card + 3) * c.radius))

/-- The balls retained after the first `k` generations `n, n-1, …, n-k+1` have been processed
(Section 7: "for `j = n, …`"). -/
def insertionSteps (t : ℝ) (L : Set (LBall d)) (n : ℕ) : ℕ → Set (Retained d)
  | 0 => ∅
  | k + 1 => insertionSteps t L n k ∪
      {Q | k ≤ n ∧ ∃ c ∈ L, c.label.generation = n - k ∧
        IsInsertionOutcome t (Retained.ball '' insertionSteps t L n k) c Q}

/-- The retained balls of orthogonal insertion started at the top generation `n`. -/
def insertionFrom (t : ℝ) (L : Set (LBall d)) (n : ℕ) : Set (Retained d) :=
  insertionSteps t L n (n + 1)

-- NOTE: the paper starts at "`j = n, …, 9`" for a hierarchy at stage `n`, while
-- `holes p H` carries no `n`. Every generation down to `0` is processed (none below `9` occurs in
-- a hierarchy), and the starting generation is any bound of the generations.
/-- The retained balls of orthogonal insertion on `𝓛` with dilation `t`, for any top generation
`n` bounding the generations of `𝓛` (the result does not depend on `n`:
`retained_eq_insertionFrom`). A list with unbounded generations is not a list of a hierarchy at
any stage and has no starting generation; the family is then empty. -/
def retained (t : ℝ) (L : Set (LBall d)) : Set (Retained d) :=
  {Q | ∃ n : ℕ, (∀ c ∈ L, c.label.generation ≤ n) ∧ Q ∈ insertionFrom t L n}

/-- The retained balls with their assigned labels. -/
def obstacleBalls (t : ℝ) (L : Set (LBall d)) : Set (LBall d) := Retained.ball '' retained t L

/-- The fixed obstacle `K^{(t)}(𝓛)`: the (open) union of the retained balls (Section 7). -/
def fixedObstacle (t : ℝ) (L : Set (LBall d)) : Set (PDE.Vec d) := ballsUnion (obstacleBalls t L)

/-- The retained balls of generation larger than `k`. -/
def higherRetained (t : ℝ) (L : Set (LBall d)) (k : ℕ) : Set (LBall d) :=
  {B ∈ obstacleBalls t L | k < B.label.generation}

/-- The quantifier prefix of `p.fixed`: `ℋ` admissible at stage `n`, `𝓛` an `A`-rescaled list
with `1 ≤ A ≤ 2 C_attach`, and `1.05 ≤ t ≤ 2.50` (Section 7). -/
def ForFixedLists (d : ℕ)
    (Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → ℕ → Set (Label d) →
      ℝ → Set (LBall d) → ℝ → Prop) : Prop :=
  ForHierarchyScales d fun K α S => ∀ (n : ℕ) (H : Set (Label d)),
    IsAdmissibleHierarchy S n H → ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cAttach d →
    ∀ L : Set (LBall d), IsRescaledList H A L → ∀ t : ℝ, 1.05 ≤ t → t ≤ 2.50 →
    Ψ K α S n H A L t

/-- `D` has Lipschitz boundary: near every boundary point, `D` is in some direction `e` the strict
subgraph of a Lipschitz function of the orthogonal variable (Section 7). -/
def HasLipschitzBoundary (D : Set (PDE.Vec d)) : Prop :=
  ∀ q ∈ frontier D, ∃ e : PDE.Vec d, PDE.vecEuclideanNorm e = 1 ∧ ∃ r : ℝ, 0 < r ∧
    ∃ (M : ℝ) (φ : PDE.Vec d → ℝ),
      (∀ x y, |φ x - φ y| ≤ M * PDE.vecEuclideanNorm (x - y)) ∧
        ∀ x ∈ eBall q r, (x ∈ D ↔ PDE.vecDot x e < φ (x - PDE.vecDot x e • e))


end IsotropicDrift.Construction

end
