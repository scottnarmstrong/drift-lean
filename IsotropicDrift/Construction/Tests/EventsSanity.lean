/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift.Construction.Run
import IsotropicDrift.Construction.NonVacuity

/-!
# Sanity checks of the good events and the run (proved; edge stages)

`𝒢_0` is the explicit two-clause event, `𝒢_{n+1} = 𝒯_n ∩ ℐ_n ∩ 𝒞_{n+1}`, the cap has no date to
test at stage `0`, and the clauses (s), (b) of `GoodEventBounds` are the clauses `SealAt`,
`ResidualBoundAt` used by `p.records`(iii).
-/

open MeasureTheory Filter Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

example (p : ConstructionParams d) (kit : Kit d) (run : Run d) :
    good p kit run 0 = stageZeroGood p run := good_zero p kit run

example (p : ConstructionParams d) (run : Run d)
    (G : ∀ j, j < 0 → (Fin d → ℤ) → Realization d → Prop) (z : Fin d → ℤ) (ω : Realization d) :
    capEvent p run 0 G z ω :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

example {p : ConstructionParams d} {D : Set (Hole d)} {n : ℕ} {σ : ℝ}
    {st : State d} {ω : Realization d} {z : Fin d → ℤ}
    (h : GoodEventBounds p D n σ st ω z) : SealAt p D n st ω z ∧ ResidualBoundAt p D n st ω z :=
  ⟨h.1, h.2.2⟩

end IsotropicDrift.Construction
