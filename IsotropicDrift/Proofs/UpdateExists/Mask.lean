/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The mask `𝒫_n^-` is open

The mask is the union of the regions `I_n(B)` of the bases `B` of the active records; a base is a
ball and a region is a union of a ball and of holes, so the mask is open (in particular
measurable; Section 11).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem mask_isOpen (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (c : RepairCtx d)
      (n : ℕ), c.p = ⟨K, E, α, T, η, Λ⟩ → IsAdmissibleHierarchy T n (c.st n).labels →
      IsOpen (c.mask n) := by
  apply ForHierarchyScales.mono (updRes_geometry hd)
  intro K α T hgeo E η Λ c n hc hH
  obtain ⟨p, ω, good, st, upd⟩ := c
  dsimp only at hc hH ⊢
  subst hc
  have hopen : ∀ D ∈ holes (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) (st n).labels,
      IsOpen D.carrier := fun D hD => ((hgeo E η Λ n (st n) hH).hole D hD).1
  have hball : ∀ (y : PDE.Vec d) (r : ℝ), IsOpen (eBall y r) := fun y r =>
    isOpen_lt (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have : (RepairCtx.mask ⟨⟨K, E, α, T, η, Λ⟩, ω, good, st, upd⟩ n) =
      ⋃ q ∈ RepairCtx.activeAfter ⟨⟨K, E, α, T, η, Λ⟩, ω, good, st, upd⟩ n,
        ⋃ B ∈ {B | RepairCtx.IsBase ⟨⟨K, E, α, T, η, Λ⟩, ω, good, st, upd⟩ q (n + 1) B},
          region (holes (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) (st n).labels) B := by
    ext x
    simp only [RepairCtx.mask, RepairCtx.regionAt, RepairCtx.holes, mem_iUnion, mem_ofPred_eq,
      exists_prop]
  rw [this]
  refine isOpen_biUnion fun q _ => isOpen_biUnion fun B hB => ?_
  obtain ⟨y, r, -, rfl⟩ := hB
  exact (hball y _).union (isOpen_biUnion fun D hD => isOpen_iUnion fun _ => hopen D hD)

end IsotropicDrift.Construction

end
