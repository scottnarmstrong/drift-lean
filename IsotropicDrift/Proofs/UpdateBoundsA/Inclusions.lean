/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Enlargement.Inclusions
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.Enlargement.ConstructionTheorems
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.GeometryLinks.Links

/-!
# Inclusions of the enlargement chain used in Step 2 (Section 11)

`𝒲₀ = 𝒰_n ⊆ 𝒲₂ ⊆ 𝒲₄ ⊆ 𝒦_n`, so that `ℝ^d ∖ 𝒲₄ ⊇ V_ext`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `𝒲₀ ⊆ 𝒲₂ ⊆ 𝒲₄ ⊆ 𝒦_n`. -/
theorem dilated_inclusions (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ (E : ExtraConstants d) (η Lam : ℝ),
        let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
        removedSet p n H = dilatedSet p n H 0 ∧
        dilatedSet p n H 0 ⊆ dilatedSet p n H 2 ∧ dilatedSet p n H 2 ⊆ dilatedSet p n H 4 ∧
        dilatedSet p n H 4 ⊆ oldObstacleSet H := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (enlargement_inclusions hd)
    (ForHierarchyScales.and (enlargement_chain hd) (obstacle_nesting hd)))
  intro K α S ⟨hInc, hChain, hNest⟩ n H hH E η Lam
  have hH' : IsAdmissibleHierarchy S (n + 1) H :=
    ⟨⟨fun β hβ => ⟨(hH.1.1 β hβ).1, (hH.1.1 β hβ).2.1, (hH.1.1 β hβ).2.2.trans (Nat.le_succ _)⟩,
      hH.1.2⟩, hH.2⟩
  have hStep := (hChain n H hH').2.1
  refine ⟨by rw [dilatedSet_eq_wSet]; exact wSet_zero n H, ?_, ?_, ?_⟩
  · simp only [dilatedSet_eq_wSet]
    exact (hStep 0).trans (hStep 1)
  · simp only [dilatedSet_eq_wSet]
    exact (hStep 2).trans (hStep 3)
  · simp only [dilatedSet_eq_wSet]
    refine ((hInc n H hH').1.trans ?_).trans (hNest n H hH).1
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂_of_mem hβ.1 ?_
    change PDE.vecEuclideanNorm (x - β.center) < 2.50 * β.radius
    change PDE.vecEuclideanNorm (x - β.center) < 1.51 * β.radius at hxβ
    have := (hH.1.1 β hβ.1).1
    linarith only [hxβ, this]

end IsotropicDrift.Construction

end
