/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomTopo.BoxHull

/-! # The merging procedure for box hulls (Section 14)

`IsBoxHulls r c s 𝒢` says that `𝒢` is a partition of the marked indices `s` into nonempty groups
whose bounding boxes `boxHull r c G` (of the cubes `1.5 q_i`) are pairwise disjoint and have all
sides at most `1.5 r |G|`.

`exists_isBoxHulls`: such a partition always exists. Proof: start from singletons; while two
groups have intersecting bounding boxes, replace them by their union (the number of groups drops).
Boxes that meet have intersecting coordinate intervals, so the side of the merged box is at most
the sum of the two sides.
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations

variable {ι : Type*} {d : ℕ} {r : ℝ}

/-- `𝒢` is a partition of the finite set `s` of marked cubes into groups whose bounding boxes are
pairwise disjoint, with sides at most `1.5 r |G|`. -/
structure IsBoxHulls (r : ℝ) (c : ι → Vec d) (s : Finset ι) (𝒢 : Finset (Finset ι)) : Prop where
  nonempty : ∀ G ∈ 𝒢, G.Nonempty
  subset : ∀ G ∈ 𝒢, G ⊆ s
  cover : ∀ i ∈ s, ∃ G ∈ 𝒢, i ∈ G
  disjoint_groups : (𝒢 : Set (Finset ι)).PairwiseDisjoint id
  side_le : ∀ G ∈ 𝒢, ∀ k, boxHi r c G k - boxLo r c G k ≤ 3 * r / 2 * G.card
  disjoint_hulls : (𝒢 : Set (Finset ι)).Pairwise fun G G' => Disjoint (boxHull r c G) (boxHull r c G')

/-- The partial invariant during merging (box disjointness not yet required). -/
private structure Merging (r : ℝ) (c : ι → Vec d) (s : Finset ι) (P : Finset (Finset ι)) : Prop where
  nonempty : ∀ G ∈ P, G.Nonempty
  subset : ∀ G ∈ P, G ⊆ s
  cover : ∀ i ∈ s, ∃ G ∈ P, i ∈ G
  disjoint_groups : (P : Set (Finset ι)).PairwiseDisjoint id
  side_le : ∀ G ∈ P, ∀ k, boxHi r c G k - boxLo r c G k ≤ 3 * r / 2 * G.card

private theorem merging_singletons [DecidableEq ι] (c : ι → Vec d) (s : Finset ι) :
    Merging r c s (s.image fun i => ({i} : Finset ι)) where
  nonempty := by
    intro G hG
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hG
    simp
  subset := by
    intro G hG
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hG
    simpa using hi
  cover := fun i hi => ⟨{i}, Finset.mem_image_of_mem _ hi, by simp⟩
  disjoint_groups := by
    intro G hG G' hG' hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG')
    have : i ≠ j := fun h => hne (by rw [h])
    simpa [Function.onFun] using this
  side_le := by
    intro G hG k
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hG
    rw [boxHi_singleton, boxLo_singleton]
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    linarith

private theorem merging_merge [DecidableEq ι] {r : ℝ} {c : ι → Vec d} {s : Finset ι}
    {P : Finset (Finset ι)} (h : Merging r c s P) {G G' : Finset ι} (hG : G ∈ P) (hG' : G' ∈ P)
    (hne : G ≠ G') (hmeet : ¬ Disjoint (boxHull r c G) (boxHull r c G')) :
    Merging r c s (insert (G ∪ G') ((P.erase G).erase G')) ∧
      (insert (G ∪ G') ((P.erase G).erase G')).card < P.card := by
  have hdis : Disjoint G G' := h.disjoint_groups hG hG' hne
  have hGn := h.nonempty G hG
  have hG'n := h.nonempty G' hG'
  have hnot : G ∪ G' ∉ (P.erase G).erase G' := by
    intro hmem
    have hH : G ∪ G' ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    have hH1 : G ∪ G' ≠ G := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem) |>.symm.symm
    have hH2 : G ∪ G' ≠ G' := Finset.ne_of_mem_erase hmem
    obtain ⟨i, hi⟩ := hGn
    have hdj := h.disjoint_groups hH hG hH1
    exact Finset.disjoint_left.mp hdj (Finset.mem_union_left _ hi) hi
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hH
    · exact hGn.mono Finset.subset_union_left
    · exact h.nonempty H (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hH))
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hH
    · exact Finset.union_subset (h.subset G hG) (h.subset G' hG')
    · exact h.subset H (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hH))
  · intro i hi
    obtain ⟨H, hH, hiH⟩ := h.cover i hi
    by_cases h1 : H = G
    · exact ⟨G ∪ G', Finset.mem_insert_self _ _, Finset.mem_union_left _ (h1 ▸ hiH)⟩
    by_cases h2 : H = G'
    · exact ⟨G ∪ G', Finset.mem_insert_self _ _, Finset.mem_union_right _ (h2 ▸ hiH)⟩
    exact ⟨H, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hH⟩⟩),
      hiH⟩
  · rw [Finset.coe_insert]
    refine (h.disjoint_groups.subset ?_).insert ?_
    · intro H hH
      exact Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hH))
    · intro H hH _
      have hH' := Finset.mem_coe.mp hH
      have hH2 : H ≠ G' := Finset.ne_of_mem_erase hH'
      have hH1 : H ≠ G := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hH')
      have hH0 : H ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hH')
      exact Finset.disjoint_union_left.mpr
        ⟨(h.disjoint_groups hH0 hG hH1).symm, (h.disjoint_groups hH0 hG' hH2).symm⟩
  · intro H hH k
    rcases Finset.mem_insert.mp hH with rfl | hH
    · obtain ⟨x, hx1, hx2⟩ := Set.not_disjoint_iff.mp hmeet
      rw [boxHi_union hGn hG'n, boxLo_union hGn hG'n, Finset.card_union_of_disjoint hdis]
      have a1 := hx1.1 k
      have a2 := hx1.2 k
      have b1 := hx2.1 k
      have b2 := hx2.2 k
      have sG := h.side_le G hG k
      have sG' := h.side_le G' hG' k
      push_cast
      rcases max_cases (boxHi r c G k) (boxHi r c G' k) with ⟨m1, -⟩ | ⟨m1, -⟩ <;>
        rcases min_cases (boxLo r c G k) (boxLo r c G' k) with ⟨m2, -⟩ | ⟨m2, -⟩ <;>
        rw [m1, m2] <;> nlinarith [boxHi_sub_boxLo_ge (r := r) (c := c) hGn k,
          boxHi_sub_boxLo_ge (r := r) (c := c) hG'n k]
    · exact h.side_le H (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hH)) k
  · have hc := Finset.card_insert_of_notMem hnot
    rw [hc, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hG'⟩),
      Finset.card_erase_of_mem hG]
    have : 2 ≤ P.card := by
      have := Finset.card_le_card (show {G, G'} ⊆ P by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hG
        · rw [Finset.mem_singleton.mp hx]; exact hG')
      simpa [Finset.card_pair hne] using this
    omega

private theorem exists_merged [DecidableEq ι] (r : ℝ) (c : ι → Vec d) (s : Finset ι) :
    ∀ n : ℕ, ∀ P : Finset (Finset ι), P.card = n → Merging r c s P →
      ∃ 𝒢, IsBoxHulls r c s 𝒢 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hn h
    by_cases hex : ∃ G ∈ P, ∃ G' ∈ P, G ≠ G' ∧ ¬ Disjoint (boxHull r c G) (boxHull r c G')
    · obtain ⟨G, hG, G', hG', hne, hmeet⟩ := hex
      obtain ⟨h', hlt⟩ := merging_merge h hG hG' hne hmeet
      exact ih _ (hn ▸ hlt) _ rfl h'
    · push Not at hex
      exact ⟨P, h.nonempty, h.subset, h.cover, h.disjoint_groups, h.side_le,
        fun G hG G' hG' hne => hex G hG G' hG' hne⟩

/-- **Existence of box hulls** (Section 14, box variant). Every finite set `s` of marked cubes
`1.5 q_i` has a partition into groups whose bounding boxes are pairwise disjoint. -/
theorem exists_isBoxHulls (c : ι → Vec d) (s : Finset ι) :
    ∃ 𝒢 : Finset (Finset ι), IsBoxHulls r c s 𝒢 := by
  classical
  exact exists_merged r c s _ _ rfl (merging_singletons c s)

end IsotropicDrift.Foundations
