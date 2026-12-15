/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.Configurations
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Construction.Reference
public import IsotropicDrift.Frozen.Defs.IsCGData
public import IsotropicDrift.Frozen.Defs.ExcessAtMost
public import IsotropicDrift.Frozen.Defs.MatrixExcess
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParametersM
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Frozen.Defs.ScaleParametersMShifted
public import IsotropicDrift.Frozen.Defs.NSub
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import Mathlib.Data.Set.Card
public import IsotropicDrift.Construction.OpNorm
public import PDEFoundation.Sobolev.W1p.Local
public import IsotropicDrift.Frozen.Defs.IsSolZero
public import IsotropicDrift.Frozen.Defs.CgEnergy
public import PDEFoundation.Sobolev.H1.ZeroBoundary

/-!
# Definitions for `l.S` (Section 12)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The intermediate marked closure after `j` descending generation steps, starting at `n`.
At generation `k`, add the closed `12 r̂`-balls whose closed `24 r̂`-balls meet the set already
formed (Section 10). Steps stop after generation 9. -/
def markedClosureSteps (H : Set (Label d)) (seed : Set (PDE.Vec d)) (n : ℕ) :
    ℕ → Set (PDE.Vec d)
  | 0 => seed
  | j + 1 =>
    let E := markedClosureSteps H seed n j
    let k := n - j
    E ∪ ⋃ β ∈ {β ∈ H | 9 ≤ k ∧ β.generation = k ∧
      (closedEBall β.center (24 * (cRad d * β.radius)) ∩ E).Nonempty},
      closedEBall β.center (12 * (cRad d * β.radius))

/-- The marked closure `F(Σ)` of a stage-`n` hierarchy (Section 10). -/
def markedClosure (H : Set (Label d)) (n : ℕ) (seed : Set (PDE.Vec d)) : Set (PDE.Vec d) :=
  markedClosureSteps H seed n (n + 1 - 9)

/-- The labels selected during the descending construction of `F(Σ)` (Section 10). -/
def markedLabels (H : Set (Label d)) (n : ℕ) (seed : Set (PDE.Vec d)) : Set (Label d) :=
  {β ∈ H | 9 ≤ β.generation ∧ β.generation ≤ n ∧
    (closedEBall β.center (24 * (cRad d * β.radius)) ∩
      markedClosureSteps H seed n (n - β.generation)).Nonempty}

/-- The maximal `r̂` at generation `k`, with value zero for an empty generation (Section 10). -/
noncomputable def markedMaxRadius (H : Set (Label d)) (k : ℕ) : ℝ :=
  sSup ((fun β : Label d => cRad d * β.radius) '' {β ∈ H | β.generation = k})

/-- `u ∈ W^{1,p}_loc(U)` with weak gradient `Du` (Section 12). -/
def IsW1pLocOn (U : Set (PDE.Vec d)) (p : ℝ≥0∞) (u : PDE.Vec d → ℝ)
    (Du : PDE.Vec d → PDE.Vec d) : Prop :=
  PDE.HasWeakGradientOn U u Du ∧ ∀ K : Set (PDE.Vec d), IsCompact K → K ⊆ U →
    MemLp u p (volume.restrict K) ∧ ∀ i : Fin d, MemLp (fun x => Du x i) p (volume.restrict K)

/-- `u, v` are potentials of a minimizer `X = (∇u+∇v, c∇u - cᵗ∇v)` of `e.cg.def` for `(Q, c)` at
the load `(p, q)` (Section 6, `l.cg`(a)). -/
def IsCGPotentials (Q : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d) (p q : PDE.Vec d)
    (u v : PDE.H1Function Q) : Prop :=
  ∃ φ : PDE.H10Function Q, ∃ g : PDE.Vec d → PDE.Vec d, IsSolZero Q g ∧
    (∀ (φ' : PDE.H10Function Q) (g' : PDE.Vec d → PDE.Vec d), IsSolZero Q g' →
      cgEnergy Q c (fun x => p + φ.grad x) (fun x => q + g x) ≤
        cgEnergy Q c (fun x => p + φ'.grad x) (fun x => q + g' x)) ∧
    ∀ᵐ x ∂volume.restrict Q,
      p + φ.grad x = u.grad x + v.grad x ∧
        q + g x = PDE.matVecMul (c x) (u.grad x) - PDE.matVecMul (c x).transpose (v.grad x)

/-- `D_P = P · B_σ P` (Section 12). -/
noncomputable def loadEnergy (σ : ℝ) (p q : PDE.Vec d) : ℝ :=
  dotProduct (vec2 p q) (Matrix.mulVec (bSigma σ) (vec2 p q))


end IsotropicDrift.Construction

end
