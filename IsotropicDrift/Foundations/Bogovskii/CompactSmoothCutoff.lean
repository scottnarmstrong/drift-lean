/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth cutoffs on the compact sets used by the round constructions

A compact set inside an open set has a smooth cutoff equal
to one in a neighbourhood of the compact set.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- A smooth compactly supported cutoff in an open neighbourhood
of a prescribed compact set. -/
theorem exists_compactSmoothCutoff_one_nhds {d : ℕ} {K U : Set (Vec d)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ U ∧ (∀ᶠ x in 𝓝ˢ K, η x = 1) := by
  obtain ⟨L, hLc, hLcl, hKL, hLU⟩ := exists_compact_closed_between hK hU hKU
  obtain ⟨η, hη, hηzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (I := 𝓘(ℝ, Vec d)) hK.isClosed hKL
  have hs : Function.support η ⊆ L := fun x hx => by
    by_contra hn
    exact hx (hηzero x hn)
  exact ⟨η, η.contMDiff.contDiff, HasCompactSupport.of_support_subset_isCompact hLc hs,
    (closure_minimal hs hLcl).trans hLU, hη⟩

end IsotropicDrift.Foundations.Bogovskii
