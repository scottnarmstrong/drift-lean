/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
import IsotropicDrift.Proofs.Enlargement.Attachment
import IsotropicDrift.Proofs.Enlargement.Inclusions
import IsotropicDrift.Proofs.Holes.Removed
import IsotropicDrift.Proofs.Holes.RemovedSubsetHoles

/-! # Consequences of enlargement for the removed set and auxiliary lists -/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`d.bigobstacle`, the removed set** (Section 7): `𝒰_n ⊆ B_{1.51}[ℋ] ⊆ ⋃𝒟(ℋ)`. -/
theorem removed_subset_holes (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      ballsUnion (removedBalls H n) ⊆ ballUnion 1.51 H ∧
        ballUnion 1.51 H ⊆ ⋃ D ∈ holeSet H, D.carrier := by
  exact removed_subset_holes_of_enlargement_inclusions hd (enlargement_inclusions hd)

/-- **`l.closure`, moreover** (Section 7): the balls of each `𝒲_i` form a
`1.51 C_attach`-rescaled list of `ℋ_{n+1}`. -/
theorem closure_wBalls_rescaled (hd : 3 ≤ d) :
    ForEnlargement d fun _ _ _ n H => ∀ i : Fin 8,
      IsRescaledList (upTo H (n + 1)) (1.51 * cAttach d) (wBalls n H i) := by
  exact closure_wBalls_rescaled_of_enlargement_attached hd (enlargement_attached hd)

end IsotropicDrift.Construction

end
