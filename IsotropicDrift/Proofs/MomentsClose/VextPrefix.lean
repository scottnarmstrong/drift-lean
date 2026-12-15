/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
import IsotropicDrift.Proofs.MomentsClose.VextVolume
import IsotropicDrift.Proofs.Density.Context

/-! # `V_ext` has positive volume under the construction prefix

The hypothesis `hvol` of `chi_log_sum`: `0 < |V_ext|` for every admissible hierarchy, for the
parameters of the construction (`vext_volume_pos`).
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- For every admissible hierarchy the exterior `V_ext` has positive volume. -/
theorem forConstructionsK_vext_volume_pos (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p _ _ _ _ _ => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy p.S n H → 0 < MeasureTheory.volume (Vext p H) :=
  forConstructionsK_of_hierarchyScales (vext_volume_pos hd) _ (fun _ hQ n H hH => hQ n H hH)

end IsotropicDrift.Construction

end
