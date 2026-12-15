/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import IsotropicDrift.Frozen.Defs.Mat2
public import IsotropicDrift.Frozen.Defs.VecPair
public import IsotropicDrift.Frozen.Defs.IsSolZero
public import IsotropicDrift.Frozen.Defs.CgEnergy

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- `A` satisfies `e.cg.def`: it is symmetric and, for every `P = (p, q) ∈ ℝ^{2d}`,
`½ P·A P` is the minimum (attained least value) of `⨍_U ½ X·𝐀_c X` over
`X ∈ P + L²_{pot,0}(U) × L²_{sol,0}(U)`, where `L²_{pot,0}(U) = ∇H¹₀(U)` (Section 6). -/
def IsCoarseGrainedMatrix (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d) (A : Mat2 d) :
    Prop :=
  A.IsSymm ∧ ∀ p q : PDE.Vec d,
    IsLeast
      {e : ℝ | ∃ φ : PDE.H10Function U, ∃ g : PDE.Vec d → PDE.Vec d, IsSolZero U g ∧
        e = cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x)}
      ((1 / 2 : ℝ) * dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)))

end IsotropicDrift

end
