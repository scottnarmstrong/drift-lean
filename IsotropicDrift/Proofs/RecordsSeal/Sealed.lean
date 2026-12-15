/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Proofs.InductionStep.EventsLocal

/-!
# `p.records`, step 2: sealed holes (Section 13)

Assume `𝒢_t(z)`. A hole `D ∈ 𝒟_n` meeting `z + 34T□₀` and missing `𝒫_n^-` is selected by (R7),
whose window `z + 56T□₀` contains `z + 34T□₀`; it passes by `p.update`(c), and `e'_t = 0` a.e. on it
by `p.update`(b). The three facts are the hypotheses, in the form the statements of
`update_b`, `update_c` and `update_record_selected` take at one history.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- **Sealed holes** (Section 13): `e'_t = 0` a.e. on every hole of `𝒟_n` meeting `z + 34T□₀` and
missing `𝒫_n^-`. -/
theorem recordsSeal_sealed (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ}
    (hsel : ∀ D ∈ holes c.p (c.st n).labels,
      (D.carrier ∩ cube (latticePoint z) (56 * c.p.S.r (n + 1))).Nonempty →
      Disjoint D.carrier (c.mask n) → IsSelectedHole c.p n (c.mask n) (c.st n) c.ω D)
    (hpass : ∀ D : Hole d, IsSelectedHole c.p n (c.mask n) (c.st n) c.ω D →
      (D.carrier ∩ cube (latticePoint z) (34 * c.p.S.r (n + 1))).Nonempty →
      IsPassingHole c.p n (c.mask n) (c.st n) c.ω D)
    (hzero : ∀ D : Hole d, IsPassingHole c.p n (c.mask n) (c.st n) c.ω D →
      ∀ᵐ x ∂volume.restrict D.carrier, c.eNew n x = 0)
    (hT : 0 ≤ c.p.S.r (n + 1)) :
    ∀ D ∈ c.holes n, (D.carrier ∩ cube (latticePoint z) (34 * c.p.S.r (n + 1))).Nonempty →
      Disjoint D.carrier (c.mask n) → ∀ᵐ x ∂volume.restrict D.carrier, c.eNew n x = 0 := by
  intro D hD hmeet hdisj
  have hmeet' : (D.carrier ∩ cube (latticePoint z) (56 * c.p.S.r (n + 1))).Nonempty :=
    hmeet.mono (inter_subset_inter_right _ (cube_subset_cube_of_le _ (by linarith only [hT])))
  exact hzero D (hpass D (hsel D hD hmeet' hdisj) hmeet) |>.mono fun x hx => hx

end IsotropicDrift.Construction.RecordsSeal

end
