/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Proofs.Clearing.Poincare
import IsotropicDrift.Proofs.Extension.Extension

/-!
# `p.extension`, closed

Proposition `p.extension` (Section 8): the conditional assembly
`p_extension_of_clearing_poincare` is discharged by `p_clearing_poincare`
(`p.clearing`(ii)). The constants of the two theorems are merged inside the
conditional assembly.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Proposition `p.extension`** (Section 8). -/
theorem p_extension (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∃ ext : Set (Label d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ,
      ∀ p, ExtSpec κ p ext :=
  p_extension_of_clearing_poincare hd (p_clearing_poincare hd)

end IsotropicDrift.Construction

end
