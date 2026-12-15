/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Foundations.ConstitutiveCore.FillGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# The free fill is local in the labels (Section 11)

The free fill `freeFill kit H c L g` reads the hierarchy only through the components of `H(3.6)`
meeting the window `cube c L`, which lie in the tripled cube.  Two hierarchies which agree on the
labels centred in a set containing the `3.6`-balls meeting the tripled cube have the same free fill.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Proofs.UpdateMeasMass

variable {d : ℕ}

open scoped Classical in
/-- The free fill is the component fill on the component union and the datum off it. -/
theorem freeFill_eq_ite (kit : Kit d) (H : Set (Label d)) (c : Vec d) (L : ℝ) (g : Vec d → ℝ) :
    freeFill kit H c L g = fun y =>
      if y ∈ fillComponents H (cube c L) then
        kit.fillComp (labelsInside H 3.6 (fillComponents H (cube c L))) (fillComponents H (cube c L))
          (fun y' => g (foldCube c L y')) y
      else g y := by
  funext y
  rfl

/-- The component union is monotone under agreement of the labels near it. -/
theorem fillComponents_subset_of_agree {H H' : Set (Label d)} {U Q V : Set (Vec d)}
    (hA : fillComponents H U ⊆ Q)
    (hV : ∀ β ∈ H, (eBall β.center (3.6 * (cRad d * β.radius)) ∩ Q).Nonempty → β.center ∈ V)
    (hag : ∀ β ∈ H, β.center ∈ V → β ∈ H') : fillComponents H U ⊆ fillComponents H' U := by
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz
  have hC : connectedComponentIn (fillBalls H 3.6) y ⊆ fillBalls H' 3.6 := by
    intro x hx
    have hxA : x ∈ fillComponents H U := mem_iUnion₂.mpr ⟨y, hy, hx⟩
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp (connectedComponentIn_subset _ _ hx)
    exact mem_iUnion₂.mpr ⟨β, hag β hβ (hV β hβ ⟨x, hxβ, hA hxA⟩), hxβ⟩
  have hyH' : y ∈ fillBalls H' 3.6 := hC (mem_connectedComponentIn hy.1)
  have hsub := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hy.1) hC
  exact mem_iUnion₂.mpr ⟨y, ⟨hyH', hy.2⟩, hsub hzy⟩

/-- **The free fill is determined by the labels near the tripled cube.** -/
theorem freeFill_eq_of_agree (kit : Kit d) {H H' : Set (Label d)} {c : Vec d} {L : ℝ}
    {V : Set (Vec d)} (g : Vec d → ℝ)
    (hA : fillComponents H (cube c L) ⊆ cube c (3 * L))
    (hA' : fillComponents H' (cube c L) ⊆ cube c (3 * L))
    (hpos : ∀ β ∈ H ∪ H', 0 < 3.6 * (cRad d * β.radius))
    (hV : ∀ β ∈ H ∪ H', (eBall β.center (3.6 * (cRad d * β.radius)) ∩ cube c (3 * L)).Nonempty →
      β.center ∈ V)
    (hag : ∀ β, β.center ∈ V → (β ∈ H ↔ β ∈ H')) :
    freeFill kit H c L g = freeFill kit H' c L g := by
  have h1 := fillComponents_subset_of_agree hA (fun β hβ => hV β (Or.inl hβ))
    (fun β hβ hc => (hag β hc).1 hβ)
  have h2 := fillComponents_subset_of_agree hA' (fun β hβ => hV β (Or.inr hβ))
    (fun β hβ hc => (hag β hc).2 hβ)
  have hAA : fillComponents H (cube c L) = fillComponents H' (cube c L) := Subset.antisymm h1 h2
  have hI : labelsInside H 3.6 (fillComponents H (cube c L)) =
      labelsInside H' 3.6 (fillComponents H' (cube c L)) := by
    rw [← hAA]
    have hcen (β : Label d) (hr : 0 < 3.6 * (cRad d * β.radius)) :
        β.center ∈ eBall β.center (3.6 * (cRad d * β.radius)) := by
      change vecEuclideanNorm (β.center - β.center) < _
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hr
    ext β
    constructor
    · rintro ⟨hβ, hb⟩
      have hr := hpos β (Or.inl hβ)
      exact ⟨(hag β (hV β (Or.inl hβ) ⟨β.center, hcen β hr, hA (hb (hcen β hr))⟩)).1 hβ, hb⟩
    · rintro ⟨hβ, hb⟩
      have hr := hpos β (Or.inr hβ)
      exact ⟨(hag β (hV β (Or.inr hβ) ⟨β.center, hcen β hr, hA' (hAA ▸ hb (hcen β hr))⟩)).2 hβ,
        hb⟩
  rw [freeFill_eq_ite, freeFill_eq_ite, hI, hAA]

end IsotropicDrift.Proofs.UpdateMeasMass

end
