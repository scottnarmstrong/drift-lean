/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The `m`th increment `b_m - b_{m-1}`, with `b_{-1} = 0`. -/
def increment {Ω : Type*} (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (m : ℕ) (ω : Ω) :
    PDE.Vec d → PDE.Vec d :=
  match m with
  | 0 => bs 0 ω
  | k + 1 => fun x => bs (k + 1) ω x - bs k ω x

end IsotropicDrift

end
