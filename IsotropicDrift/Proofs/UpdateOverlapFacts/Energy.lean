/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompareB.EnergyHS
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Foundations.UnitCore.QuotientRamp

/-!
# The energy constant of the cells, at the level of `ForHierarchyScales` (Section 11)

`ovf_cellEnergyAt`: `UpdateD.CellEnergyAt p kit (cellEnergyConst d κ.C)` for every kit with
`FillIISpec κ p kit.fillComp` at parameters with `κ.Standing p`; the constant is chosen after `κ`
and before every other parameter.  `ovf_sqrt_le_cellEnergyConst`: the energy constant is at least
`(3/2)^{d/2}`, the constant of the affine cells.
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateOverlapFacts

variable {d : ℕ}

/-- The energy constant dominates the one of the affine cells. -/
theorem ovf_sqrt_le_cellEnergyConst (hd : 0 < d) (c : ℝ) :
    Real.sqrt ((3 / 2 : ℝ) ^ d) ≤ UpdateCells.cellEnergyConst d c := by
  unfold UpdateCells.cellEnergyConst
  refine Real.sqrt_le_sqrt ?_
  have hB : (1 : ℝ) ≤ 24 * UpdateCells.cellBallConst d c := by
    unfold UpdateCells.cellBallConst UpdateCells.cellMaxConst
    have h1 : (0 : ℝ) ≤ Real.sqrt d := Real.sqrt_nonneg _
    have h2 : (16 : ℝ) ≤ 2 * (Real.sqrt d + 8) := by linarith only [h1]
    have h3 : (0 : ℝ) ≤ 196 * c ^ 2 := by positivity
    nlinarith only [h2, h3]
  have hA : (3 / 2 : ℝ) ^ d ≤ (((8 * d + 1) ^ d : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ (by norm_num) (by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith only [this]) d
  have hA0 : (0 : ℝ) ≤ (((8 * d + 1) ^ d : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith only [hA, hB, hA0]

/-- **The cell energy constant** `C_E = cellEnergyConst d κ.C`, chosen after `κ` (Section 11):
`e.upd.energy` holds at every parameters satisfying the standing facts of the kit constants. -/
theorem ovf_cellEnergyAt (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      κ.Standing p → FillIISpec κ p kit.fillComp → 1 ≤ Λ →
      UpdateD.CellEnergyAt p kit (UpdateCells.cellEnergyConst d κ.C) := by
  have hall := (UpdateCompareB.cmpb_threshold_facts hd κ).and (ForHierarchyScales.and
    (Foundations.UnitCore.exists_conductor_quotient_ramp hd)
    (ForHierarchyScales.and (obstacle_nesting hd) (removed_subset_holes hd)))
  refine ForHierarchyScales.mono hall ?_
  rintro K α T ⟨⟨hcE, hg0, hg100, hgap⟩, hramp, hnest, -⟩ E η Λ kit p hstand hfill hΛ1
  exact UpdateCompareB.cmpb_cellEnergyAt hd (p := p) (kit := kit) hstand hfill hcE hΛ1 hg0 hg100
    (fun n H hH => hgap n H hH) (fun n H hH => hramp n H hH)
    (fun n H hH => (hnest n H hH).1)

end IsotropicDrift.UpdateOverlapFacts

end
