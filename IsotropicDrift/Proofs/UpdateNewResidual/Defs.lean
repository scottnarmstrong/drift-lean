/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel

/-!
# p.update, Step 6, second half: scalar quantities (Section 11)

`ovBound p n ν = e_ov = r^{0.99 δ₁} l_ν^{-1/2} d_ν` (Section 11).
-/

@[expose] public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `e_ov = r^{0.99 δ₁} l^{-1/2} d_ν` (Section 11). -/
noncomputable def ovBound (p : ConstructionParams d) (n ν : ℕ) : ℝ :=
  p.S.r n ^ (0.99 * p.K.delta1 p.α) * substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν

/-- The side `R_{ν-1}` of the cube of the incoming bound (Section 11): `R_{ν-1}` for `ν ≥ 1` and
`R_{-1} = R_0 + 20 s_1` for `ν = 0`. -/
noncomputable def workSideBefore (p : ConstructionParams d) (n ν : ℕ) : ℝ :=
  if ν = 0 then workSide p n 0 + 20 * substepScale p n 1 else workSide p n (ν - 1)

end IsotropicDrift.Construction

end
