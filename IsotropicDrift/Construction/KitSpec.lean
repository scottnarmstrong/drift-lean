/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Construction.KitFill
public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Construction.KitFlat

/-!
# The specification of the kit
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ### B7. The specification of the kit -/

/-- The properties of the Section 8 operators at parameters `p` and constants `κ`, and
agreement with the bumps fixed in `κ` (Section 8, Section 11). -/
def KitSpec (κ : KitConstants d) (p : ConstructionParams d) (kit : Kit d) :
    Prop :=
  LiftSpec κ p kit.lift ∧ ExtSpec κ p kit.ext ∧
    FillISpec κ p kit.fillPhi kit.fillL kit.fillLAdj ∧ FillIISpec κ p kit.fillComp ∧
    FillBorelSpec p kit.fillPhi kit.fillL kit.fillLAdj kit.fillComp ∧
    SweepSpec κ p kit.sweepQ kit.sweepTheta ∧ FlatSpec κ kit.currentRep ∧
    kit.mollifier = κ.mollifier ∧ kit.partition = κ.partition


end IsotropicDrift.Construction

end
