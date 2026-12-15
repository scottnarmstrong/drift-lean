/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Frozen.Defs.CRad
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.Label

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

open scoped Classical in
/-- The face modification `c^{∂Q}_σ` (`e.ind.face`): `σ Id` on `Q ∩ B_{4 r̂_β}(x_β)` for each
`β ∈ ℋ` whose detector `B_{R_sep r̃_β}(x_β)` meets `∂Q`, and `c` elsewhere. -/
noncomputable def faceModified (K : DimensionalConstants d) (H : Set (Label d))
    (Q : Set (PDE.Vec d)) (σ : ℝ) (c : PDE.Vec d → PDE.Mat d) : PDE.Vec d → PDE.Mat d :=
  fun x =>
    if x ∈ ⋃ β ∈ H, ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty),
        Q ∩ eBall β.center (4 * (cRad d * β.radius))
    then σ • (1 : PDE.Mat d) else c x

end IsotropicDrift

end
