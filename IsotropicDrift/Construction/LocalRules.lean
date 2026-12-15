/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Frozen.Defs.Cube

/-!
# Local rules for fields and real families (Section 6)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ### C5. Local rules for fields and real families (Section 6) -/

/-- (Loc) for a rule producing a pair `(ρ, h)`: the local integrals over every bounded open `U`
are `F_m(U^{(R)})`-measurable on the realization space (as `IsLocalState`, without the marked
configurations). (Section 4; Section 6) -/
def IsLocalFieldPair (Lam : ℝ) (m : ℕ) (R : ℝ) (F : Realization d → FieldPair d) : Prop :=
  ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
    Measurable[realSigmaOn Lam m (thicken R U)]
      (fun ω : RealSpace d Lam => localIntegrals U (F ω.1).values)

/-- (Loc) for a family of real-valued (or vector-valued) quantities indexed by points `x ∈ ℝ^d`
(for instance the cell masses `Y_W`, indexed by the centre of `W`): `f x` is
`F_m(x + 2R□₀)`-measurable on the realization space (Section 11, "Step 3 (iii)"). -/
def IsLocalReal {β : Type*} [MeasurableSpace β] (Lam : ℝ) (m : ℕ) (R : ℝ)
    (f : PDE.Vec d → Realization d → β) : Prop :=
  ∀ x : PDE.Vec d, Measurable[realSigmaOn Lam m (cube x (2 * R))] (fun ω : RealSpace d Lam => f x ω.1)


end IsotropicDrift.Construction

end
