/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Geometry of one hole used in `l.patch`(b)

The root radius is positive, the hole is a measurable set, and it lies in the equation ball
(Section 11).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.PatchB

open Construction PDE

variable {d : ℕ}

/-- The hole `D ∈ 𝒟_n` has a positive root radius, is measurable, and lies in `B_{1.8 R}(x_D)`. -/
theorem patch_b_geometry (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
      0 < D.rootRadius ∧ MeasurableSet D.carrier ∧
        D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius) := by
  apply ForHierarchyScales.mono (hole_roots hd)
  intro K α S hRoots n H hH D hD
  obtain ⟨⟨β, hβ, _, hr, _⟩, _, _, hDb⟩ := hRoots n H hH D hD
  have hR : 0 < D.rootRadius := by
    rw [hr]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  refine ⟨hR, ?_, hDb.trans (eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hR.le))⟩
  have hu : IsOpen (ballsUnion (obstacleBalls 2.50 (holeList H))) :=
    isOpen_iUnion fun Q => isOpen_iUnion fun _ => eBall_isOpen Q.center Q.radius
  obtain ⟨x, _, he⟩ := hD.1
  rw [← he]
  exact hu.connectedComponentIn.measurableSet

end IsotropicDrift.Foundations.PatchB

end
