/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Reference
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.IsCGData
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mean of coarse-grained matrices (Section 4) and the reference scalar of a mean
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `X = 𝔼 A(Q; c)`: the entrywise mean of the coarse-grained matrices of `c(ω)` on `Q`, which
are integrable (Section 4). -/
def IsMeanCoarseGrained {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Q : Set (PDE.Vec d))
    (c : Ω → PDE.Vec d → PDE.Mat d) (X : Mat2 d) : Prop :=
  ∃ A : Ω → Mat2 d, (∀ᵐ ω ∂P, IsCoarseGrainedMatrix Q (c ω) (A ω)) ∧
    (∀ i j, Integrable (fun ω => A ω i j) P) ∧ X = Matrix.of fun i j => ∫ ω, A ω i j ∂P


end IsotropicDrift.Construction

end
