/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Frozen.Defs.IsCovariantField
public import IsotropicDrift.Frozen.Defs.IsCovariantHierarchy

/-!
# Covariance of the stage fields and hierarchy (Section 3, Section 15)

The fields `ρ_n`, `h_n` and the hierarchy `ℋ_n` of a state satisfying (H1) are `ℤ^d`-covariant
local rules: functions of the realization commuting with integer translations.
-/

public section

namespace IsotropicDrift.Construction.StructureInternal

variable {d : ℕ}

/-- `ρ_n` is a covariant field (H1). -/
theorem isCovariantField_rho {Ω : Type*} {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {st : Realization d → State d}
    (hst : IsShiftCovariantState st) :
    IsCovariantField a bs (fun ω => (st (realize a bs ω)).fields.rho) := by
  refine ⟨fun a' bs' => (st ⟨a', bs'⟩).fields.rho, fun ω => rfl, fun z a' bs' => ?_⟩
  exact (hst z ⟨a', bs'⟩).1

/-- `h_n` is a covariant field (H1). -/
theorem isCovariantField_h {Ω : Type*} {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {st : Realization d → State d}
    (hst : IsShiftCovariantState st) :
    IsCovariantField a bs (fun ω => (st (realize a bs ω)).fields.h) := by
  refine ⟨fun a' bs' => (st ⟨a', bs'⟩).fields.h, fun ω => rfl, fun z a' bs' => ?_⟩
  exact (hst z ⟨a', bs'⟩).2.1

/-- `ℋ_n` is a covariant hierarchy (H1). -/
theorem isCovariantHierarchy_labels {Ω : Type*} {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {st : Realization d → State d}
    (hst : IsShiftCovariantState st) :
    IsCovariantHierarchy a bs (fun ω => (st (realize a bs ω)).labels) := by
  refine ⟨fun a' bs' => (st ⟨a', bs'⟩).labels, fun ω => rfl, fun z a' bs' => ?_⟩
  exact (hst z ⟨a', bs'⟩).2.2.1

end IsotropicDrift.Construction.StructureInternal

end
