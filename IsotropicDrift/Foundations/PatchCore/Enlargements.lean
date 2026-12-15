/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
import IsotropicDrift.Proofs.Enlargement.ConstructionTheorems
import IsotropicDrift.Proofs.Enlargement.Inclusions
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.RemovedSubsetHoles
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The increasing pairs and active region for patching

The two triples in Section 11 have their outer enlargement inside
the holes by Section 11. This identifies the prescribed union in Section 11.
-/

public section

open Set
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

private theorem ballsSet_dilatedBalls (p : ConstructionParams d) (n : ℕ)
    (H : Set (Label d)) (i : Fin 8) :
    ballsSet (dilatedBalls p n H i) = wSet n H i := by
  unfold ballsSet dilatedBalls wSet ballsUnion
  ext x
  simp only [mem_iUnion, exists_prop, mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
    exact ⟨B, hB, hx⟩
  · rintro ⟨B, hB, hx⟩
    exact ⟨B.toLabel, ⟨B, hB, rfl⟩, hx⟩

private theorem admissible_next_stage {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) : IsAdmissibleHierarchy S (n + 1) H :=
  ⟨⟨fun β hβ => ⟨(hH.1.1 β hβ).1, (hH.1.1 β hβ).2.1,
    (hH.1.1 β hβ).2.2.trans (Nat.le_succ _)⟩, hH.1.2⟩, hH.2⟩

/-- For either triple at Section 11, both successive pairs are
increasing pairs and the outer member lies in the union of the holes (Section 11). -/
theorem patch_enlargement_pairs (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ)
        (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
        let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
        let Us := dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩
        let Vs := dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩
        let Us' := dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩
        IsIncreasingPairBalls p n Us Vs ∧ IsIncreasingPairBalls p n Vs Us' ∧
        ballsSet Us ⊆ ballsSet Vs ∧ ballsSet Vs ⊆ ballsSet Us' ∧
        ballsSet Us' ⊆ ⋃ D' ∈ holeSet H, D'.carrier := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (enlargement_inclusions hd)
      (ForHierarchyScales.and (enlargement_chain hd)
        (removed_subset_holes_of_enlargement_inclusions hd (enlargement_inclusions hd)))))
  intro K α S ⟨hRoots, hInclusions, hChain, hHoles⟩ E η Lam n H hH D hD tr htr
  obtain ⟨⟨β, hβ, _⟩, _⟩ := hRoots n H hH D hD
  have hn : 8 ≤ n := (by decide : 8 ≤ 9).trans
    ((hH.1.1 β hβ).2.1.trans (hH.1.1 β hβ).2.2)
  have hH' := admissible_next_stage hH
  have hStep := (hChain n H hH').2.1
  have hAll : wSet n H 4 ⊆ ⋃ D' ∈ holeSet H, D'.carrier := by
    refine ((hInclusions n H hH').1.trans ?_).trans (hHoles n H hH).2
    exact iUnion₂_mono' fun β hβ => ⟨β, hβ.1, subset_rfl⟩
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hPair (i : Fin 7) (hi : 1 ≤ i.succ.val) :
      IsIncreasingPairBalls p n (dilatedBalls p n H i.castSucc)
        (dilatedBalls p n H i.succ) :=
    ⟨hn, H, hH', i.succ, hi, i.castSucc, rfl, rfl, rfl⟩
  rcases htr with rfl | rfl
  · change IsIncreasingPairBalls p n (dilatedBalls p n H 0) (dilatedBalls p n H 1) ∧
      IsIncreasingPairBalls p n (dilatedBalls p n H 1) (dilatedBalls p n H 2) ∧ _
    refine ⟨hPair 0 (by decide), hPair 1 (by decide), ?_⟩
    simp only [ballsSet_dilatedBalls]
    exact ⟨hStep 0, hStep 1, (hStep 2).trans ((hStep 3).trans hAll)⟩
  · change IsIncreasingPairBalls p n (dilatedBalls p n H 2) (dilatedBalls p n H 3) ∧
      IsIncreasingPairBalls p n (dilatedBalls p n H 3) (dilatedBalls p n H 4) ∧ _
    refine ⟨hPair 2 (by decide), hPair 3 (by decide), ?_⟩
    simp only [ballsSet_dilatedBalls]
    exact ⟨hStep 2, hStep 3, hAll⟩

/-- The active components in Section 11 have union `D ∩ U'` (Section 11).
The only geometric input is the containment in Section 11. -/
theorem union_components_inside_patch_hole {H : Set (Label d)} {D : Hole d}
    (hD : D ∈ holeSet H) {U' : Set (Vec d)}
    (hU' : U' ⊆ ⋃ D' ∈ holeSet H, D'.carrier) :
    (⋃ x ∈ {x ∈ U' | connectedComponentIn U' x ⊆ D.carrier},
      connectedComponentIn U' x) = D.carrier ∩ U' := by
  have hsub : U' ⊆ ballsUnion (obstacleBalls 2.50 (holeList H)) := by
    intro x hx
    obtain ⟨D', hD', hxD'⟩ := mem_iUnion₂.mp (hU' hx)
    exact component_subset hD'.1 hxD'
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact ⟨hy.2 hxy, connectedComponentIn_subset _ _ hxy⟩
  · intro x hx
    have hcomp : connectedComponentIn U' x ⊆ D.carrier :=
      preconnected_subset_component hD.1 isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans hsub) (mem_connectedComponentIn hx.2) hx.1
    exact mem_iUnion₂_of_mem (show x ∈ {x ∈ U' | connectedComponentIn U' x ⊆ D.carrier}
      from ⟨hx.2, hcomp⟩) (mem_connectedComponentIn hx.2)

end IsotropicDrift.Foundations.PatchCore
