/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.ShiftField

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- A random field is `ℤ^d`-covariant: it is a function of the realization `(a, b₀, b₁, …)` that
commutes with the integer translations (Section 3; Section 6). -/
def IsCovariantField {Ω E : Type*} (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (F : Ω → PDE.Vec d → E) : Prop :=
  ∃ Φ : (PDE.Vec d → PDE.Mat d) → (ℕ → PDE.Vec d → PDE.Vec d) → PDE.Vec d → E,
    (∀ ω, F ω = Φ (a ω) (fun k => bs k ω)) ∧
      ∀ (z : Fin d → ℤ) (a' : PDE.Vec d → PDE.Mat d) (bs' : ℕ → PDE.Vec d → PDE.Vec d),
        Φ (shiftField z a') (fun k => shiftField z (bs' k)) = shiftField z (Φ a' bs')

end IsotropicDrift

end
