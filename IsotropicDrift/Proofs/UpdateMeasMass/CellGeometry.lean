/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Foundations.ConstitutiveCore.FillGeometry
import IsotropicDrift.Proofs.UpdateCells.Scales
import IsotropicDrift.Proofs.UpdateCells.CellSolution
import IsotropicDrift.Foundations.ConstitutiveCore.FillPlateau
import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry

/-!
# The geometry of the labels near a cell (Section 11)

At large scales the labels of an admissible hierarchy have expanded radii at most `r_{n-1}/10⁶`, the
generations are separated by a factor `γ ≤ 1/100`, and the components of `H(3.6)` meeting a cell
`2W` lie in `6W`.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Proofs.UpdateMeasMass

variable {d : ℕ}

/-- **The geometry of the labels near a cell.** -/
theorem cell_geometry (hd : 3 ≤ d) :
    ForParamsK (d := d) fun _ _ p _ => ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 / 100 ∧
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
        (∀ β ∈ H, ∀ β' ∈ H, β.generation < β'.generation →
          cRad d * β.radius ≤ γ * (cRad d * β'.radius)) ∧
        (∀ β ∈ H, 0 < cRad d * β.radius ∧ cRad d * β.radius ≤ p.rShifted (n + 1) / 10 ^ 6) ∧
        ∀ xW : Vec d,
          8 * uStar H (cube xW (2 * p.rShifted (n + 1))) ≤ 2 * p.rShifted (n + 1) ∧
          fillComponents H (cube xW (2 * p.rShifted (n + 1))) ⊆
            cube xW (3 * (2 * p.rShifted (n + 1))) := by
  refine UpdateCells.forParamsK_of_standing hd _ (fun _ => 1) (fun _ => le_rfl) ?_
  intro κ p kit hstand hfill _ hLam _ hadm hg0 hg100 _ _
  refine ⟨gHole p.S, hg0, hg100, fun n H hH => ⟨(hadm n H hH).1, fun β hβ => ⟨?_, (hadm n H hH).2 β hβ⟩,
    fun xW => ?_⟩⟩
  · exact expanded_radius_pos hH hβ
  · have hsize := UpdateCells.eight_uStar_le (p := p) (n := n) (xW := xW) (hadm n H hH).2
    exact ⟨hsize, fillComponents_subset_tripled hH hg0 hg100 (hadm n H hH).1 hsize⟩

end IsotropicDrift.Proofs.UpdateMeasMass

end
