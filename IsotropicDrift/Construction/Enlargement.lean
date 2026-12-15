/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import Mathlib.Analysis.Convex.Hull

/-!
# Increasing removed sets: Proposition `p.enlargement` (Section 7)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ## Increasing removed sets: Proposition `p.enlargement` (Section 7) -/

/-- `ν_a(y) = (y - a)/|y - a|`, used only for `y ≠ a` (Section 7). -/
noncomputable def unitNormal (a y : PDE.Vec d) : PDE.Vec d :=
  (PDE.vecEuclideanNorm (y - a))⁻¹ • (y - a)

/-- `T`: the balls of `U` whose sphere meets `∂(⋃U)` in `B_{10√d R}(p)`; the trial is
`(p, R)` (Section 7). -/
def contactBalls (U : Set (LBall d)) (q : PDE.Vec d × ℝ) : Set (LBall d) :=
  {B ∈ U | (frontier B.ball ∩ frontier (ballsUnion U) ∩
    eBall q.1 (10 * Real.sqrt d * q.2)).Nonempty}

/-- `T'`: the balls of `T` whose open ball meets `B_{2.5R}(p)` (Section 7). -/
def nearBalls (U : Set (LBall d)) (q : PDE.Vec d × ℝ) : Set (LBall d) :=
  {B ∈ contactBalls U q | (B.ball ∩ eBall q.1 (2.5 * q.2)).Nonempty}

/-- The trial `B_R(p)` is retained: it is not contained in `⋃U` and every ball of `T'` has depth
at least `-ϑ_d R` at `p` (Section 7). -/
def IsRetainedTrial (U : Set (LBall d)) (q : PDE.Vec d × ℝ) : Prop :=
  ¬ eBall q.1 q.2 ⊆ ballsUnion U ∧
    ∀ B ∈ nearBalls U q,
      -(varthetaD d * q.2) ≤ B.radius - PDE.vecEuclideanNorm (q.1 - B.center)

/-- One move `(p, R) ↦ (p - (M-2) R u, M R)`, where `u` is the direction of the vector of least
norm in the convex hull of `{ν_a(p) : B_H(a) ∈ T}` (Section 7). A move happens when the trial is
not contained in `⋃U` and some ball of `T'` fails the depth test. -/
def MoveStep (U : Set (LBall d)) (q q' : PDE.Vec d × ℝ) : Prop :=
  ¬ eBall q.1 q.2 ⊆ ballsUnion U ∧
    (∃ B ∈ nearBalls U q,
      B.radius - PDE.vecEuclideanNorm (q.1 - B.center) < -(varthetaD d * q.2)) ∧
    (∀ B ∈ contactBalls U q, q.1 ≠ B.center) ∧
    ∃ v ∈ convexHull ℝ ((fun B : LBall d => unitNormal B.center q.1) '' contactBalls U q),
      v ≠ 0 ∧
      (∀ w ∈ convexHull ℝ ((fun B : LBall d => unitNormal B.center q.1) '' contactBalls U q),
        PDE.vecEuclideanNorm v ≤ PDE.vecEuclideanNorm w) ∧
      q'.1 = q.1 - ((mAttach d - 2) * q.2) • ((PDE.vecEuclideanNorm v)⁻¹ • v) ∧
      q'.2 = mAttach d * q.2

/-- The trial `q` is reached from `start` by `k` moves. -/
inductive MoveChain (U : Set (LBall d)) (start : PDE.Vec d × ℝ) :
    ℕ → PDE.Vec d × ℝ → Prop
  | zero : MoveChain U start 0 start
  | succ {k : ℕ} {q q' : PDE.Vec d × ℝ} :
      MoveChain U start k q → MoveStep U q q' → MoveChain U start (k + 1) q'

/-- The first trial `(1 + μ_n) B` of a ball `B` (Section 7). -/
noncomputable def firstTrial (n : ℕ) (B : LBall d) : PDE.Vec d × ℝ :=
  (B.center, (1 + muStage d n) * B.radius)

/-- `B'` is the ball retained for the ball `B` of `𝒲_{i-1}` against `U` in a phase of stage `n`:
`(1 + μ_n/4)B` is not contained in `⋃U`, and `B'` is a retained trial reached from
`(1 + μ_n)B` by moves (Section 7). -/
def IsRebuilt (n : ℕ) (U : Set (LBall d)) (B B' : LBall d) : Prop :=
  B'.label = B.label ∧ ¬ (B.dilate (1 + muStage d n / 4)).ball ⊆ ballsUnion U ∧
    (∃ k : ℕ, MoveChain U (firstTrial n B) k (B'.center, B'.radius)) ∧
    IsRetainedTrial U (B'.center, B'.radius)

/-- The balls of a phase after the top family and the `k` generations `N-1, …, N-k` below the top
generation `N` have been placed (Section 7). -/
def rebuildSteps (n N : ℕ) (top prev : Set (LBall d)) : ℕ → Set (LBall d)
  | 0 => top
  | k + 1 => rebuildSteps n N top prev k ∪
      {B' | ∃ B ∈ prev, k < N ∧ B.label.generation = N - (k + 1) ∧
        IsRebuilt n (rebuildSteps n N top prev k) B B'}

/-- A phase with top generation `N`: the given top balls, then all lower generations rebuilt in
decreasing order from the balls `prev` of the preceding set. -/
def rebuildPhase (n N : ℕ) (top prev : Set (LBall d)) : Set (LBall d) :=
  rebuildSteps n N top prev N

/-- One of the phases `𝒲_1, …, 𝒲_5`: the balls of generation `n` are dilated by `1 + μ_n`
(Section 7). -/
noncomputable def dilateTop (n : ℕ) (prev : Set (LBall d)) : Set (LBall d) :=
  LBall.dilate (1 + muStage d n) '' {B ∈ prev | B.label.generation = n}

/-- The new top balls `B_{c r̃_β}(x_β)`, `k_β = n+1`; `c = 1.10` for `𝒲_6` and `c = 1.50` for
`𝒲_7` (Section 7). -/
def newTop (n : ℕ) (H : Set (Label d)) (c : ℝ) : Set (LBall d) :=
  (fun β : Label d => (⟨β, β.center, c * β.radius⟩ : LBall d)) '' {β ∈ H | β.generation = n + 1}

/-- The balls of `𝒲_0, …, 𝒲_7` at stage `n`, from those of `𝒲_0` (Section 7). -/
noncomputable def enlargementPhases (n : ℕ) (H : Set (Label d)) (W₀ : Set (LBall d)) :
    Fin 8 → Set (LBall d) :=
  let W₁ := rebuildPhase n n (dilateTop n W₀) W₀
  let W₂ := rebuildPhase n n (dilateTop n W₁) W₁
  let W₃ := rebuildPhase n n (dilateTop n W₂) W₂
  let W₄ := rebuildPhase n n (dilateTop n W₃) W₃
  let W₅ := rebuildPhase n n (dilateTop n W₄) W₄
  let W₆ := rebuildPhase n (n + 1) (newTop n H 1.10) W₅
  let W₇ := rebuildPhase n (n + 1) (newTop n H 1.50) W₆
  ![W₀, W₁, W₂, W₃, W₄, W₅, W₆, W₇]

/-- The balls of the increasing removed set `𝒰_n`: `𝒰_0 = ∅` and `𝒰_{n+1} = 𝒲_7` at stage `n`
(Section 7). Step `n` reads only the labels of generation `n+1` of `H` besides `𝒰_n`. -/
noncomputable def removedBalls (H : Set (Label d)) : ℕ → Set (LBall d)
  | 0 => ∅
  | n + 1 => enlargementPhases n H (removedBalls H n) 7

/-- The balls of `𝒲_i`, `0 ≤ i ≤ 7`, at stage `n` for `ℋ_{n+1}`. -/
noncomputable def wBalls (n : ℕ) (H : Set (Label d)) (i : Fin 8) : Set (LBall d) :=
  enlargementPhases n H (removedBalls H n) i

/-- The open set `𝒲_i`. -/
noncomputable def wSet (n : ℕ) (H : Set (Label d)) (i : Fin 8) : Set (PDE.Vec d) :=
  ballsUnion (wBalls n H i)

/-- The top generation of `𝒲_{i+1}`: `n` for `𝒲_1, …, 𝒲_5` and `n+1` for `𝒲_6, 𝒲_7`. -/
def phaseTopGen (n : ℕ) (i : Fin 7) : ℕ := if (i : ℕ) < 5 then n else n + 1

/-- The quantifier prefix of `p.enlargement`: `ℋ_{n+1}` admissible at stage `n+1`
(Section 7). -/
def ForEnlargement (d : ℕ)
    (Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → ℕ → Set (Label d) →
      Prop) : Prop :=
  ForHierarchyScales d fun K α S => ∀ (n : ℕ) (H : Set (Label d)),
    IsAdmissibleHierarchy S (n + 1) H → Ψ K α S n H


end IsotropicDrift.Construction

end
