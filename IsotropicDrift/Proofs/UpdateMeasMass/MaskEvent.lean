/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
import Mathlib.Topology.Separation.Hausdorff

/-!
# Disjointness from a random open set (Section 11)

If a random open set has measurable slices `{ω | x ∈ P ω}`, then `Q ∩ P ω = ∅` is a measurable
event, for every set `Q`: it suffices to test a countable dense subset of `Q`.
-/

public section

open Set MeasureTheory PDE

namespace IsotropicDrift.Proofs.UpdateMeasMass

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **Disjointness from a random open set with measurable slices is measurable.** -/
theorem measurableSet_disjoint_of_slices {P : Ω → Set (Vec d)} (hP : ∀ ω, IsOpen (P ω))
    (hs : ∀ x, MeasurableSet {ω | x ∈ P ω}) (Q : Set (Vec d)) :
    MeasurableSet {ω | Disjoint Q (P ω)} := by
  obtain ⟨D, hDQ, hDc, hDd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace Q).exists_countable_dense_subset
  have heq : {ω | Disjoint Q (P ω)} = ⋂ q ∈ D, {ω | q ∈ P ω}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, Set.disjoint_left]
    constructor
    · intro h q hq hqP
      exact h (hDQ hq) hqP
    · intro h x hxQ hxP
      obtain ⟨q, hqP, hqD⟩ := _root_.mem_closure_iff.1 (hDd hxQ) _ (hP ω) hxP
      exact h q hqD hqP
  rw [heq]
  exact MeasurableSet.biInter hDc fun q _ => (hs q).compl

end IsotropicDrift.Proofs.UpdateMeasMass

end
