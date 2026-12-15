/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Density.Context

/-!
# The trivial statement under the construction prefix

`ForConstructionsK.of_env` needs a starting statement under the prefix; the trivial one
serves when a deterministic statement about the scales and the hypotheses of the prefix suffice.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The trivial statement holds under the construction prefix. -/
theorem trivialForConstructionsK :
    ForConstructionsK (d := d) fun _ _ _ _ _ _ => True :=
  forConstructionsK_of_hierarchyScales (Q := fun _ _ _ => True)
    (ForHierarchyScales.of_eventually_mBase _ fun _ _ _ => ⟨0, fun _ _ => trivial⟩)
    (fun _ => True) fun _ _ => trivial

end IsotropicDrift.Construction

end
