/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RecordsBuild.Lift

/-!
# From a parameter statement to the construction prefix, with the statement kept implicit
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- A deterministic parameter statement `Q` is a statement under the construction prefix. -/
theorem recordsSeal_lift {Q : ConstructionParams d → Prop} (h : ForParameters Q) :
    ForConstructionsK fun p _ _ _ _ _ => Q p :=
  recordsBuild_forConstructionsK_of_forParameters h _ fun _ _ _ _ _ _ hq => hq

end IsotropicDrift.Construction.RecordsSeal

end
