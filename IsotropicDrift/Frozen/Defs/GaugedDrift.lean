/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.Matrix

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The drift `aᵗ∇ρ + ρ b - ∇·h`, with the column divergence `(∇·h)_j = Σ_i ∂_i h_{ij}`
(`e.ind.gauge`, `e.gauge.def`); `Dρ` is the weak gradient of `ρ` and `Dh i j` that of `h_{ij}`. -/
def gaugedDrift (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d) (ρ : PDE.Vec d → ℝ)
    (Dρ : PDE.Vec d → PDE.Vec d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d) :
    PDE.Vec d → PDE.Vec d :=
  fun x j => PDE.matVecMul (a x).transpose (Dρ x) j + ρ x * b x j - ∑ i, Dh i j x i

end IsotropicDrift

end
