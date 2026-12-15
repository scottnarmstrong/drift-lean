/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import IsotropicDrift.Frozen.Defs.RestrictField

@[expose] public section

open MeasureTheory

namespace IsotropicDrift

variable {d : ℕ}

/-- (A1) Stationarity: the joint law of `(a, b₀, b₁, …)` is invariant under the translations
`x ↦ x + z`, `z ∈ ℤ^d`. -/
def Stationarity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) : Prop :=
  ∀ z : Fin d → ℤ,
    P.map (fun ω => restrictField Set.univ (fun x => a ω (x + latticePoint z))
        (fun m x => bs m ω (x + latticePoint z))) =
      P.map (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω))

end IsotropicDrift

end
