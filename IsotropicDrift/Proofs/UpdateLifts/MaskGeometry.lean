/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Foundations.PatchCore.HoleGeometry
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateLifts.HoleSeparation

/-!
# Holes and the mask `𝒫_n^-` (Section 11)

For an admissible hierarchy, the three mask-geometry hypotheses of
`trial_solve_exists_unique_regular` hold for `Pm = c.mask n`, `st = c.st n`: a hole meeting
`𝒫_n^-` lies in it (complete incidence of the bases, Section 13), the holes are locally finite, and a
hole missing `𝒫_n^-` has closure missing `closure 𝒫_n^-`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Mask geometry** (Section 11). For an admissible hierarchy at stage `n`, the holes of `st = c.st n`
and the mask `Pm = 𝒫_n^- = c.mask n`: a hole meeting the mask lies in it, the holes are
locally finite, a hole missing the mask does not touch `closure Pm`. -/
theorem mask_geometry (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (c : RepairCtx d)
      (n : ℕ), c.p = ⟨K, E, α, T, η, Λ⟩ → IsAdmissibleHierarchy T n (c.st n).labels →
      (∀ D ∈ holes c.p (c.st n).labels, ¬ Disjoint D.carrier (c.mask n) →
        D.carrier ⊆ c.mask n) ∧
      LocallyFinite (fun D : ↥(holes c.p (c.st n).labels) => D.1.carrier) ∧
      (∀ D ∈ holes c.p (c.st n).labels, Disjoint D.carrier (c.mask n) →
        ∀ z ∈ closure (c.mask n), z ∉ closure D.carrier) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (updRes_geometry hd)
    (Foundations.PatchCore.hole_gen_lt_and_radius_le_of_meets_patch_ball hd))
  intro K α T ⟨hgeom, hgen⟩ E η Λ c n hc hH
  obtain ⟨p, ω, good, st, upd⟩ := c
  dsimp only at hc hH ⊢
  subst hc
  have hG := hgeom E η Λ n (st n) hH
  have hgen' := fun D (hD : D ∈ holes (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) (st n).labels)
    D' (hD' : D' ∈ holes (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) (st n).labels) hne hmeet =>
    (hgen n (st n).labels hH D hD D' hD' hne hmeet).1
  have hPm : ∀ x, x ∈ (RepairCtx.mask ⟨⟨K, E, α, T, η, Λ⟩, ω, good, st, upd⟩ n) ↔
      ∃ B ∈ {B | ∃ q ∈ (RepairCtx.activeAfter ⟨⟨K, E, α, T, η, Λ⟩, ω, good, st, upd⟩ n),
        RepairCtx.IsBase ⟨⟨K, E, α, T, η, Λ⟩, ω, good, st, upd⟩ q (n + 1) B},
        x ∈ region (holes (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) (st n).labels) B := by
    intro x
    constructor
    · rintro ⟨q, hq, B, hB, hx⟩
      exact ⟨B, ⟨q, hq, hB⟩, hx⟩
    · rintro ⟨B, ⟨q, hq, hB⟩, hx⟩
      exact ⟨q, hq, B, hB, hx⟩
  exact ⟨hole_subset_of_meets_regions hG hPm, holes_locallyFinite hG,
    hole_away_from_closure_regions hG hgen' hPm⟩

end IsotropicDrift.Construction

end
