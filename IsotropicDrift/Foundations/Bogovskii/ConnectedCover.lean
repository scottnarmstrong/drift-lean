/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Finset.Max

/-!
# Assembly over a finite open cover of a connected set

An induction over patches requires the next patch to meet the part
already used. Connectedness rules out a partition of the cover into
two disjoint nonempty open unions.
-/

public section

open Set

namespace IsotropicDrift.Foundations.Bogovskii

/-- A property inherited from two open sets by their union when they
overlap extends from the patches of a finite open cover to its
connected union. -/
theorem of_finset_openCover_of_isConnected {X ι : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsConnected U) (s : Finset ι) (V : ι → Set X)
    (hopen : ∀ i ∈ s, IsOpen (V i)) (hne : ∀ i ∈ s, (V i).Nonempty)
    (hcover : U = ⋃ i ∈ s, V i) (P : Set X → Prop)
    (hlocal : ∀ i ∈ s, P (V i))
    (hjoin : ∀ {A B : Set X}, IsOpen A → IsOpen B → (A ∩ B).Nonempty →
      P A → P B → P (A ∪ B)) : P U := by
  classical
  let union (t : Finset ι) : Set X := ⋃ i ∈ t, V i
  have hopen' (t : Finset ι) (ht : t ⊆ s) : IsOpen (union t) :=
    isOpen_iUnion fun i => isOpen_iUnion fun hi => hopen i (ht hi)
  have hsub (t : Finset ι) (ht : t ⊆ s) : union t ⊆ U := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    rw [hcover]
    exact mem_iUnion₂.mpr ⟨i, ht hi, hxi⟩
  have hin (i : ι) {t : Finset ι} (hi : i ∈ t) : V i ⊆ union t :=
    subset_iUnion_of_subset i (subset_iUnion_of_subset hi Subset.rfl)
  have hsome : ∃ i, i ∈ s := by
    obtain ⟨x, hx⟩ := hU.nonempty
    rw [hcover, mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, (mem_iUnion.mp hi).choose⟩
  let good : Finset (Finset ι) := s.powerset.filter (fun t => t.Nonempty ∧ P (union t))
  have hgood : good.Nonempty := by
    obtain ⟨i, hi⟩ := hsome
    refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr hi), Finset.singleton_nonempty _, ?_⟩⟩
    have he : union {i} = V i := by
      ext x
      simp only [union, mem_iUnion, Finset.mem_singleton]
      exact ⟨fun ⟨j, hj, hx⟩ => hj ▸ hx, fun hx => ⟨i, rfl, hx⟩⟩
    rw [he]
    exact hlocal i hi
  obtain ⟨t, htg, htmax⟩ := good.exists_max_image Finset.card hgood
  have htdata := Finset.mem_filter.mp htg
  have hts : t ⊆ s := Finset.mem_powerset.mp htdata.1
  have htne := htdata.2.1
  have htP := htdata.2.2
  by_cases hts' : t = s
  · have he : U = union t := by rw [hts']; exact hcover
    exact he.symm ▸ htP
  let rest := s \ t
  have hrest : rest ⊆ s := Finset.sdiff_subset
  have hdisj : union t ∩ union rest = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨x, hxt, hxr⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxr
    have his := (Finset.mem_sdiff.mp hi).1
    have hit := (Finset.mem_sdiff.mp hi).2
    have hu : union (insert i t) = union t ∪ V i := by
      ext y
      simp only [union, mem_iUnion, Finset.mem_insert, mem_union]
      constructor
      · rintro ⟨j, rfl | hj, hy⟩
        · exact Or.inr hy
        · exact Or.inl ⟨j, hj, hy⟩
      · rintro (⟨j, hj, hy⟩ | hy)
        · exact ⟨j, Or.inr hj, hy⟩
        · exact ⟨i, Or.inl rfl, hy⟩
    have hiS : insert i t ⊆ s := Finset.insert_subset_iff.mpr ⟨his, hts⟩
    have hiP : P (union (insert i t)) := hu.symm ▸
      hjoin (hopen' t hts) (hopen i his) ⟨x, hxt, hxi⟩ htP (hlocal i his)
    have hiG : insert i t ∈ good := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hiS, Finset.insert_nonempty _ _, hiP⟩
    have hcard := htmax _ hiG
    rw [Finset.card_insert_of_notMem hit] at hcard
    omega
  have hsep : U ⊆ union t ∪ union rest := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    by_cases hit : i ∈ t
    · exact Or.inl (hin i hit hxi)
    · exact Or.inr (hin i (Finset.mem_sdiff.mpr ⟨hi, hit⟩) hxi)
  have hsep' : U ∩ (union t ∩ union rest) = ∅ := by rw [hdisj, inter_empty]
  have h := isPreconnected_iff_subset_of_disjoint.mp hU.isPreconnected _ _
    (hopen' t hts) (hopen' rest hrest) hsep hsep'
  have hno : ¬ (union t ∩ union rest).Nonempty := by simp [hdisj]
  rcases h with hl | hr
  · have hst : ¬ s ⊆ t := fun h => hts' (Finset.Subset.antisymm hts h)
    obtain ⟨i, his, hit⟩ := Finset.not_subset.mp hst
    obtain ⟨x, hx⟩ := hne i his
    have hxr : x ∈ union rest := hin i (Finset.mem_sdiff.mpr ⟨his, hit⟩) hx
    exact False.elim (hno ⟨x, hl (hsub rest hrest hxr), hxr⟩)
  · obtain ⟨i, hi⟩ := htne
    obtain ⟨x, hx⟩ := hne i (hts hi)
    have hxt := hin i hi hx
    exact False.elim (hno ⟨x, hxt, hr (hsub t hts hxt)⟩)

end IsotropicDrift.Foundations.Bogovskii
