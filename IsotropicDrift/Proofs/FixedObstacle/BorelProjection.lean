/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Measurability of finite geometric tests by compact exhaustion

A closed condition together with an open condition on finite Euclidean
data has a σ-compact set of witnesses and a Borel projection.
-/

public section

open Set MeasureTheory

namespace IsotropicDrift.Construction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [SigmaCompactSpace (X × Y)] [PerfectlyNormalSpace (X × Y)]
  [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]

theorem measurableSet_exists_closed_open {C O : Set (X × Y)} (hC : IsClosed C)
    (hO : IsOpen O) : MeasurableSet {x | ∃ y, (x, y) ∈ C ∧ (x, y) ∈ O} := by
  obtain ⟨U, hU, he⟩ := hO.isClosed_compl.isGδ.eq_iInter_nat
  have hopen : O = ⋃ n, (U n)ᶜ := by
    rw [← compl_iInter, ← he, compl_compl]
  have hsig : IsSigmaCompact (C ∩ O) := by
    rw [hopen, inter_iUnion]
    refine isSigmaCompact_iUnion _ fun n => ?_
    exact isSigmaCompact_univ.of_isClosed_subset (hC.inter (hU n).isClosed_compl) (subset_univ _)
  have hproj := hsig.image continuous_fst
  obtain ⟨L, hL, hcover⟩ := hproj
  have heq : {x | ∃ y, (x, y) ∈ C ∧ (x, y) ∈ O} = Prod.fst '' (C ∩ O) := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(x, y), hy, rfl⟩
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      exact ⟨y, hxy⟩
  rw [heq, ← hcover]
  exact MeasurableSet.iUnion fun n => (hL n).isClosed.measurableSet

end IsotropicDrift.Construction
