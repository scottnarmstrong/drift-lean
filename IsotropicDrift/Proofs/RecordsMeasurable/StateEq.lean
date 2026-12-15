/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Locality

/-!
# Restriction observables of two states which agree near a window (Section 6)

The observables of `stateSigma U` are the local integrals of the fields over bounded Borel subsets of
`U` and the sets of labels and pending entries whose balls meet `U`. This file records when they
agree: for a union of label families, for a smaller window, and for fields which agree a.e. on `U`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem labelsMeeting_union (U : Set (PDE.Vec d)) (H N : Set (Label d)) :
    labelsMeeting U (H ∪ N) = labelsMeeting U H ∪ labelsMeeting U N := by
  ext β
  constructor
  · rintro ⟨hβ | hβ, hn⟩
    · exact Or.inl ⟨hβ, hn⟩
    · exact Or.inr ⟨hβ, hn⟩
  · rintro (⟨hβ, hn⟩ | ⟨hβ, hn⟩)
    · exact ⟨Or.inl hβ, hn⟩
    · exact ⟨Or.inr hβ, hn⟩

theorem labelsMeeting_congr_of_subset {U V : Set (PDE.Vec d)} (hUV : U ⊆ V)
    {H H' : Set (Label d)} (h : labelsMeeting V H = labelsMeeting V H') :
    labelsMeeting U H = labelsMeeting U H' := by
  have key : ∀ {H H' : Set (Label d)}, labelsMeeting V H = labelsMeeting V H' →
      ∀ β ∈ labelsMeeting U H, β ∈ labelsMeeting U H' := by
    intro H H' h β ⟨hβ, hn⟩
    have h1 : β ∈ labelsMeeting V H := ⟨hβ, hn.mono (inter_subset_inter_right _ hUV)⟩
    rw [h] at h1
    exact ⟨h1.1, hn⟩
  exact Set.Subset.antisymm (key h) (key h.symm)

theorem pendingMeeting_congr_of_subset {U V : Set (PDE.Vec d)} (hUV : U ⊆ V)
    {H H' : Set (PendingEntry d)} (h : pendingMeeting V H = pendingMeeting V H') :
    pendingMeeting U H = pendingMeeting U H' := by
  have key : ∀ {H H' : Set (PendingEntry d)}, pendingMeeting V H = pendingMeeting V H' →
      ∀ e ∈ pendingMeeting U H, e ∈ pendingMeeting U H' := by
    intro H H' h e ⟨he, hn⟩
    have h1 : e ∈ pendingMeeting V H := ⟨he, hn.mono (inter_subset_inter_right _ hUV)⟩
    rw [h] at h1
    exact ⟨h1.1, hn⟩
  exact Set.Subset.antisymm (key h) (key h.symm)

/-- Fields which agree a.e. on an open set have the same local integrals over its bounded Borel
subsets. -/
theorem localIntegrals_eq_of_ae {U : Set (PDE.Vec d)} (hU : MeasurableSet U) {ι : Type*}
    {F G : PDE.Vec d → ι → ℝ} (h : ∀ᵐ x ∂(volume.restrict U), ∀ o, F x o = G x o) :
    localIntegrals U F = localIntegrals U G := by
  have h' := (ae_restrict_iff' hU).mp h
  funext E o
  exact setIntegral_congr_ae E.2.1 (h'.mono fun x hx hxE => hx (E.2.2.2 hxE) o)

end IsotropicDrift.Construction

end
