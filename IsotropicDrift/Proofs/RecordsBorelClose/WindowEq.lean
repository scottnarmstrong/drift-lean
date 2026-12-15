/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelInstall.Windows
import all IsotropicDrift.Proofs.RecordsBorelInstall.Windows

/-!
# The exhausting windows are balls

`recInstWindow d k` is the ball `B_{k+1}(0)` (the body of the definition is not exposed by
`Proofs/RecordsBorelInstall/Windows`).
-/

public section

namespace IsotropicDrift.Proofs.RecordsBorelClose

open IsotropicDrift IsotropicDrift.Construction PDE

variable {d : ℕ}

private theorem rbc_recInstWindow_eq (k : ℕ) :
    IsotropicDrift.Proofs.RecordsBorelInstall.recInstWindow d k = eBall 0 ((k : ℝ) + 1) := rfl

/-- A ball `B_R(0)` containing the window `k`. -/
theorem rbc_recInstWindow_subset (k : ℕ) :
    IsotropicDrift.Proofs.RecordsBorelInstall.recInstWindow d k ⊆ eBall 0 ((k : ℝ) + 1) :=
  (rbc_recInstWindow_eq k).subset

end IsotropicDrift.Proofs.RecordsBorelClose

end
