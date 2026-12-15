/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import IsotropicDrift.Proofs.FixedObstacle.BorelStages
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Integral observations of a datum restricted to a moving open set -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace IsotropicDrift.Construction

private theorem measurableSet_active_indices {X : Type*} [MeasurableSpace X]
    (P : ℕ → X → Prop) (hP : ∀ i, MeasurableSet {x | P i x})
    (n : ℕ) (s : Finset ℕ) :
    MeasurableSet {x | @Finset.filter ℕ (fun i => P i x) (Classical.decPred _) (Finset.range n) = s} := by
  classical
  have he : {x | @Finset.filter ℕ (fun i => P i x) (Classical.decPred _) (Finset.range n) = s} =
      ⋂ i : ℕ, {x | (i < n ∧ P i x) ↔ i ∈ s} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff, Finset.mem_filter, Finset.mem_range]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hn : i < n <;> by_cases hs : i ∈ s
  · simpa only [hn, hs, true_and, iff_true] using hP i
  · simp only [hn, hs, true_and, iff_false]
    exact (hP i).compl
  · simp [hn, hs]
  · simp [hn, hs]

/-- Joint measurability of a restricted integral follows from the fixed-window
integrals and a countable cover by windows included in the domain. The datum
only needs integrability on the moving domain. -/
theorem measurable_setIntegral_inter_of_countable_cover
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) {U : X → Set Y} {g : X → Y → ℝ} {Q : ℕ → Set Y} {E : Set Y}
    (hE : MeasurableSet E) (hQ : ∀ i, MeasurableSet (Q i))
    (hCover : ∀ x, U x = ⋃ i ∈ {i : ℕ | Q i ⊆ U x}, Q i)
    (_hMeas : ∀ i, MeasurableSet {x | Q i ⊆ U x})
    (hInt : ∀ x, IntegrableOn (g x) (U x) μ)
    (hRead : ∀ s : Finset ℕ, Measurable fun x => ∫ y in E ∩ ⋃ i ∈ s, Q i, g x y ∂μ) :
    Measurable fun x => ∫ y in E ∩ U x, g x y ∂μ := by
  classical
  let active (n : ℕ) (x : X) := (Finset.range n).filter (fun i => Q i ⊆ U x)
  let W (n : ℕ) (x : X) := E ∩ ⋃ i ∈ active n x, Q i
  have hW (n : ℕ) (x : X) : MeasurableSet (W n x) :=
    hE.inter (MeasurableSet.biUnion (active n x).countable_toSet fun i _ => hQ i)
  have hFn (n : ℕ) : Measurable (fun x => ∫ y in W n x, g x y ∂μ) :=
    measurable_by_countable_cases (active n)
      (measurableSet_active_indices (fun i x => Q i ⊆ U x) _hMeas n) hRead
  apply measurable_of_tendsto_metrizable hFn
  rw [tendsto_pi_nhds]
  intro x
  have hUW : (⋃ n, W n x) = E ∩ U x := by
    ext y
    constructor
    · intro hy
      obtain ⟨n, hyE, hyQ⟩ := mem_iUnion.mp hy
      obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp hyQ
      exact ⟨hyE, (Finset.mem_filter.mp hi).2 hiy⟩
    · rintro ⟨hyE, hyU⟩
      rw [hCover x] at hyU
      obtain ⟨i, hsub, hiy⟩ := mem_iUnion₂.mp hyU
      exact mem_iUnion.mpr ⟨i + 1, hyE, mem_iUnion₂.mpr ⟨i,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hsub⟩, hiy⟩⟩
  have hMono : Monotone (fun n => W n x) := by
    intro i j hij y hy
    obtain ⟨hye, hyw⟩ := hy
    obtain ⟨k, hk, hyq⟩ := mem_iUnion₂.mp hyw
    obtain ⟨hk', hkU⟩ := Finset.mem_filter.mp hk
    exact ⟨hye, mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hk').trans_le hij), hkU⟩, hyq⟩⟩
  have hi : IntegrableOn (g x) (⋃ n, W n x) μ := hUW ▸ (hInt x).mono_set inter_subset_right
  have ht := tendsto_setIntegral_of_monotone (fun n => hW n x) hMono hi
  rwa [hUW] at ht

end IsotropicDrift.Construction
