/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Construction.GeometryInterface

/-!
# The floor of `ρ_n` on the holes meeting a clean cell

The paper, Section 11: "the holes meeting `U` miss `𝒫_n^-`, so
`ρ_n ≥ r^{-δ₁}` on them by `(R7)`".  `floor_of_selected` is this deduction: a hole meeting `U`,
where `U` misses the mask `𝒫_n^-`, misses the mask when a hole meeting the mask lies inside it; it
is then selected by `(R7)`, which includes the floor.  The clean-cell estimate takes the resulting
floor as its hypothesis.
-/

public section

open Set

namespace IsotropicDrift.UpdateCleanCell

open IsotropicDrift.Construction

variable {d : ℕ}

/-- **Floor from `(R7)`**: if the holes meeting `V` that miss `𝒫_n^-` are selected, and a hole
meeting `𝒫_n^-` lies inside it, then `ρ_n ≥ r^{-δ₁}` on every hole meeting a subset `U ⊆ V` that
misses `𝒫_n^-`. -/
theorem floor_of_selected {p : ConstructionParams d} {n : ℕ} {Pm : Set (PDE.Vec d)}
    {st : State d} {ω : Realization d} {U V : Set (PDE.Vec d)} (hUV : U ⊆ V)
    (hsel : ∀ D ∈ holes p st.labels, (D.carrier ∩ V).Nonempty → Disjoint D.carrier Pm →
      IsSelectedHole p n Pm st ω D)
    (hdich : ∀ D ∈ holes p st.labels, ¬ Disjoint D.carrier Pm → D.carrier ⊆ Pm)
    (hU : Disjoint U Pm) :
    ∀ D ∈ holes p st.labels, (D.carrier ∩ U).Nonempty →
      ∀ x ∈ D.carrier, p.S.r n ^ (-p.K.delta1 p.α) ≤ st.fields.rho x := by
  intro D hD ⟨y, hyD, hyU⟩ x hx
  have hdisj : Disjoint D.carrier Pm := by
    by_contra hnd
    exact (Set.disjoint_left.mp hU) hyU (hdich D hD hnd hyD)
  exact ((hsel D hD ⟨y, hyD, hUV hyU⟩ hdisj).2.2.2 x hx).1

end IsotropicDrift.UpdateCleanCell

end
