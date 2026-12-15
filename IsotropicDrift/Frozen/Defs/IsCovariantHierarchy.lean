/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.Label
public import IsotropicDrift.Frozen.Defs.ShiftField
public import IsotropicDrift.Frozen.Defs.LabelTranslate
public import IsotropicDrift.Frozen.Defs.LatticePoint

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- A random hierarchy is `ℤ^d`-covariant: a function of the realization such that translating
the realization by `z` moves every label by `-z`. -/
def IsCovariantHierarchy {Ω : Type*} (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (H : Ω → Set (Label d)) : Prop :=
  ∃ Ψ : (PDE.Vec d → PDE.Mat d) → (ℕ → PDE.Vec d → PDE.Vec d) → Set (Label d),
    (∀ ω, H ω = Ψ (a ω) (fun k => bs k ω)) ∧
      ∀ (z : Fin d → ℤ) (a' : PDE.Vec d → PDE.Mat d) (bs' : ℕ → PDE.Vec d → PDE.Vec d),
        Ψ (shiftField z a') (fun k => shiftField z (bs' k)) =
          Label.translate (-latticePoint z) '' Ψ a' bs'

end IsotropicDrift

end
