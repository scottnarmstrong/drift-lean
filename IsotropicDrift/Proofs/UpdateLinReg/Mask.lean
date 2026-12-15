/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.UpdateLinear.HoleGeometry
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The mask `𝒫_n^-` is open, hence measurable (Section 13)

`𝒫_n^- = ⋃_q I_n(B_q(t))` is a union of regions `I_n(B) = B ∪ ⋃{D : B_{1.85 r_D}(x_D) ∩ B ≠ ∅}` of
open balls `B` and holes `D` (which are open), so it is open.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The region of an open set is open (the holes are open). -/
theorem isOpen_regionAt (c : RepairCtx d) (h : ℕ) {B : Set (PDE.Vec d)} (hB : IsOpen B) :
    IsOpen (c.regionAt h B) := by
  refine hB.union (isOpen_iUnion fun D => isOpen_iUnion fun hD => isOpen_iUnion fun _ => ?_)
  exact hole_isOpen hD

/-- The mask `𝒫_n^-` is open. -/
theorem isOpen_mask (c : RepairCtx d) (n : ℕ) : IsOpen (c.mask n) := by
  refine isOpen_iff_forall_mem_open.mpr fun x ⟨q, hq, B, hB, hx⟩ => ?_
  obtain ⟨y, r, hl, rfl⟩ := hB
  exact ⟨c.regionAt n (recordBase q (n + 1) y r), fun z hz => ⟨q, hq, _, ⟨y, r, hl, rfl⟩, hz⟩,
    isOpen_regionAt c n (eBall_isOpen _ _), hx⟩

theorem measurableSet_mask (c : RepairCtx d) (n : ℕ) : MeasurableSet (c.mask n) :=
  (isOpen_mask c n).measurableSet

end IsotropicDrift.Construction

end
