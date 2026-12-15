/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GeometryInterface
import IsotropicDrift.Proofs.Enlargement.Contacts

/-!
# The old obstacle is open

The old obstacle `𝒦(ℋ)` is a union of open balls, hence open and measurable.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem isOpen_oldObstacle (p : ConstructionParams d) (H : Set (Label d)) :
    IsOpen (oldObstacle p H) :=
  isOpen_iUnion fun B => isOpen_iUnion fun _ => enlargement_isOpen_eBall B.center B.radius

theorem measurableSet_oldObstacle (p : ConstructionParams d) (H : Set (Label d)) :
    MeasurableSet (oldObstacle p H) :=
  (isOpen_oldObstacle p H).measurableSet

end IsotropicDrift.Construction

end
