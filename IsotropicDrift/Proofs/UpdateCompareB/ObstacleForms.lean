/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Frozen.Defs.BallUnion
import IsotropicDrift.Proofs.UpdateStage2b.Obstacle
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The obstacle inclusions used by the comparison estimate (Section 11)

Stage 3 of `e.upd.compare` uses, for an admissible hierarchy `ℋ_n` with obstacle `𝒦_n` and holes `𝒟_n`:

* `𝒦_n ⊆ closure 𝒦_n ⊆ H(3.20)` (the fill `ṽ` has `∇ṽ = 0` there);
* `𝒦_n ⊆ ⋃ 𝒟_n ⊆ H(3.20)` (`f_ν = 0` on the holes, and the fill region lies off `H(3.20)`);
* `B_{1.60}[ℋ_n] ⊆ 𝒦_n`, so the closeness `|a_n - Id| ≤ 2 c_eff` off `B_{1.60}[ℋ_n]` gives the
  ellipticity off `H(3.20)` and off `⋃ 𝒟_n`;
* `𝒰_n = removedSet ⊆ B_{1.51}[ℋ_n] ⊆ ⋃ 𝒟_n` (`d.bigobstacle`).

`cmpb_obstacle_forms` collects them in one statement under `ForHierarchyScales`.
-/

public section

open Set
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompareB

variable {d : ℕ}

/-- The inclusions among `𝒦_n`, `𝒟_n`, `H(3.20)`, `B_{1.60}[ℋ_n]` and the removed set `𝒰_n`. -/
theorem cmpb_obstacle_forms (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ)
      (st : State d), IsAdmissibleHierarchy T n st.labels →
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      oldObstacle p st.labels ⊆ closure (oldObstacle p st.labels) ∧
      closure (oldObstacle p st.labels) ⊆ fillBalls st.labels 3.20 ∧
      oldObstacle p st.labels ⊆ holeUnion p st ∧
      holeUnion p st ⊆ fillBalls st.labels 3.20 ∧
      ballUnion 1.60 st.labels ⊆ oldObstacle p st.labels ∧
      ballUnion 1.60 st.labels ⊆ holeUnion p st ∧
      ballUnion 1.60 st.labels ⊆ fillBalls st.labels 3.20 ∧
      removedSet p n st.labels ⊆ ballUnion 1.51 st.labels ∧
      ballUnion 1.51 st.labels ⊆ holeUnion p st ∧
      removedSet p n st.labels ⊆ holeUnion p st := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (UpdateStage2b.s2b_obstacle_subsets hd)
    (ForHierarchyScales.and (UpdateStage2b.s2b_obstacle_geometry hd)
      (ForHierarchyScales.and (obstacle_nesting hd) (removed_subset_holes hd))))
  intro K α T ⟨hsub, hgeo, hnest, hrem⟩ E η Λ n st hH p
  obtain ⟨hcl, hhole⟩ := hsub E η Λ n st hH
  obtain ⟨-, -, hHF⟩ := hgeo E η Λ n st hH
  obtain ⟨h1, -, -⟩ := hnest n st.labels hH
  obtain ⟨hr1, hr2⟩ := hrem n st.labels hH
  have hB : ballUnion 1.60 st.labels ⊆ oldObstacle p st.labels := fun x hx => by
    refine h1 ?_
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    have hr := (hH.1.1 β hβ).1
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    have hx' : PDE.vecEuclideanNorm (x - β.center) < 1.60 * β.radius := hxβ
    change PDE.vecEuclideanNorm (x - β.center) < 2.50 * β.radius
    linarith only [hx', hr]
  have hρ : removedSet p n st.labels ⊆ ballUnion 1.51 st.labels := hr1
  have hρh : ballUnion 1.51 st.labels ⊆ holeUnion p st := hr2
  refine ⟨subset_closure, hcl, hhole, hHF, hB, hB.trans hhole, hB.trans (subset_closure.trans hcl),
    hρ, hρh, hρ.trans hρh⟩

end IsotropicDrift.UpdateCompareB

end
