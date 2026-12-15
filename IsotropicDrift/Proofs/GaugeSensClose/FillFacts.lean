/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFill
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Consequences of `FillISpec` used by the gauge sensitivity lemma

The paper, Section 12 ("Flattened tests"). Fields vanishing on `H(9)` are
fixed by `𝓛` and `𝓛*`; `𝓛*` is the identity off `H(9)` (by duality). Only the clauses of
`FillISpec` are used, together with the measurability of the two fills (`FillMeas`), which the
specification does not record.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Measurability of the two field fills on `L^{(4d)'}`; recorded by the realizing pair of the
concrete operators but not by `FillISpec`. -/
@[expose] def FillMeas (L Ls : Set (Label d) → Set (Vec d) →
      (Vec d → Vec d) → Vec d → Vec d) (I : Set (Label d)) (Ω : Set (Vec d)) : Prop :=
  ∀ Y, FillDomL Ω Y → VecMemLp (conjExp (4 * d)) Ω (L I Ω Y) ∧
    VecMemLp (conjExp (4 * d)) Ω (Ls I Ω Y)

theorem fillBalls_eq_biUnion_ball (I : Set (Label d)) (c : ℝ) :
    fillBalls I c = ⋃ β ∈ I, eBall β.center (c * (cRad d * β.radius)) := rfl

/-- A property holding a.e. on each component through a center holds a.e. on `H_I(c)`. -/
theorem ae_fillBalls_of_components {I : Set (Label d)} (hI : I.Finite) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ β ∈ I, 0 < β.radius) {P : Vec d → Prop}
    (h : ∀ β ∈ I, ∀ᵐ x ∂volume.restrict
      (connectedComponentIn (fillBalls I c) β.center), P x) :
    ∀ᵐ x ∂volume.restrict (fillBalls I c), P x := by
  have hsub : fillBalls I c ⊆ ⋃ β ∈ I, connectedComponentIn (fillBalls I c) β.center := by
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    have hr : 0 < c * (cRad d * β.radius) :=
      mul_pos hc (mul_pos (cRad_pos d) (hpos β hβ))
    have hcen : β.center ∈ fillBalls I c :=
      mem_iUnion₂.mpr ⟨β, hβ, eBall_center_mem hr⟩
    have hball : eBall β.center (c * (cRad d * β.radius)) ⊆ fillBalls I c :=
      subset_biUnion_of_mem (u := fun β : Label d => eBall β.center (c * (cRad d * β.radius))) hβ
    exact (eBall_preconnected _ _).subset_connectedComponentIn
      (eBall_center_mem hr) hball hxβ
  exact ae_restrict_of_ae_restrict_of_subset hsub
    ((ae_restrict_biUnion_iff _ hI.countable _).mpr h)

end IsotropicDrift.Construction

end
