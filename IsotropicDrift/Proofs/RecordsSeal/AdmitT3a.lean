/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission

/-!
# `p.records`, step 6: the first clause of (T3) (Section 13)

`θ_γ e'_t = 0` a.e. on `W_γ^ext ∩ 𝒦_n`: a hole `D ∈ 𝒟_n` meeting `supp θ_γ ∩ W_γ^ext` misses `𝒫_n^-`
(complete incidence, and `supp θ_γ ∩ W_γ^ext` misses `𝒫_n^-`), meets `z + 34T□₀`, so is sealed:
`e'_t = 0` a.e. on it; the holes are countably many and cover `𝒦_n`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- **(T3), first clause** (Section 13). -/
theorem recordsSeal_T3_first (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ} {T : ℝ} {γ : GroupBall d}
    (hmeas : MeasurableSet (coreExterior γ))
    (hθoff : ∀ x ∈ coreExterior γ, c.theta n γ x ≠ 0 → x ∉ c.mask n)
    (hW : ∀ x ∈ coreExterior γ, x ∈ cube (latticePoint z) (34 * T))
    (hsealed : ∀ D ∈ c.holes n, (D.carrier ∩ cube (latticePoint z) (34 * T)).Nonempty →
      Disjoint D.carrier (c.mask n) → ∀ᵐ x ∂volume.restrict D.carrier, c.eNew n x = 0)
    (hmaskhole : ∀ D ∈ c.holes n, (D.carrier ∩ c.mask n).Nonempty → D.carrier ⊆ c.mask n)
    (hobs : oldObstacle c.p (c.st n).labels ⊆ ⋃ D ∈ c.holes n, D.carrier)
    (hcount : (c.holes n).Countable) (hmeasD : ∀ D ∈ c.holes n, MeasurableSet D.carrier) :
    ∀ᵐ x ∂(volume.restrict (coreExterior γ ∩ oldObstacle c.p (c.st n).labels)),
      c.theta n γ x • c.eNew n x = 0 := by
  have hD : ∀ D ∈ c.holes n, ∀ᵐ x ∂(volume.restrict (D.carrier ∩ coreExterior γ)),
      c.theta n γ x • c.eNew n x = 0 := by
    intro D hD
    rw [ae_restrict_iff' ((hmeasD D hD).inter hmeas)]
    by_cases hdm : Disjoint D.carrier (c.mask n)
    · by_cases hm34 : (D.carrier ∩ cube (latticePoint z) (34 * T)).Nonempty
      · have := hsealed D hD hm34 hdm
        rw [ae_restrict_iff' (hmeasD D hD)] at this
        filter_upwards [this] with x hx hxD
        rw [hx hxD.1, smul_zero]
      · refine Filter.Eventually.of_forall fun x hxD => ?_
        exact absurd ⟨x, hxD.1, hW x hxD.2⟩ hm34
    · have hm : (D.carrier ∩ c.mask n).Nonempty := by
        by_contra h
        exact hdm (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
      refine Filter.Eventually.of_forall fun x hxD => ?_
      by_contra hne
      have hθ : c.theta n γ x ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
      exact hθoff x hxD.2 hθ (hmaskhole D hD hm hxD.1)
  have hU := (ae_restrict_biUnion_iff (μ := volume) (fun D : Hole d => D.carrier ∩ coreExterior γ)
    hcount (fun x => c.theta n γ x • c.eNew n x = 0)).mpr hD
  refine ae_restrict_of_ae_restrict_of_subset ?_ hU
  rintro x ⟨hxE, hxK⟩
  obtain ⟨D, hDh, hxD⟩ := mem_iUnion₂.mp (hobs hxK)
  exact mem_iUnion₂.mpr ⟨D, hDh, hxD, hxE⟩

end IsotropicDrift.Construction.RecordsSeal

end
