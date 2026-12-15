/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.InductionStep.EventsLocal

/-!
# `p.records`, step 5: (T1) for the groups centered in `z + 33T□₀` (Section 13)

For `x_γ ∈ z + 33T□₀` the cube `x_γ + 3T□₀` lies in `z + 58T□₀`, so (T1) follows from the count of
the raw clusters: fewer than `N_{h+8}` raw clusters of date `h` meet `z + 58T□₀`, and a record is
determined by its date and its set of sites.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- **(T1)** for a group centered in `z + 33T□₀` (Section 13). -/
theorem recordsSeal_T1 (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ} {γ : GroupBall d}
    (hT : 0 ≤ c.p.S.r (n + 1))
    (hγz : γ.center ∈ cube (latticePoint z) (33 * c.p.S.r (n + 1)))
    (hcnt : ∀ h, h ≤ n → n ≤ h + 8 →
      {S | c.IsRawSites h S ∧
        (c.clusterSet h S ∩ cube (latticePoint z) (58 * c.p.S.r (n + 1))).Nonempty}.encard <
          c.p.S.capN (h + 8)) :
    c.T1 n γ := by
  intro h h1 h2
  have hsub : cube γ.center (3 * c.p.S.r (n + 1)) ⊆
      cube (latticePoint z) (58 * c.p.S.r (n + 1)) :=
    (cube_subset_of_mem hγz).trans (cube_subset_cube_of_le _ (by linarith only [hT]))
  have hU := hcnt h (by omega) (by omega)
  have hmaps : MapsTo (fun q : Record d => (q.sites : Set (PDE.Vec d)))
      {q ∈ c.recordsOfDate h | (c.cluster q ∩ cube γ.center (3 * c.p.S.r (n + 1))).Nonempty}
      {S | c.IsRawSites h S ∧
        (c.clusterSet h S ∩ cube (latticePoint z) (58 * c.p.S.r (n + 1))).Nonempty} := by
    rintro q ⟨⟨hdate, hrec⟩, k, hk, hkc⟩
    subst hdate
    exact ⟨hrec.1, k, hk, hsub hkc⟩
  have hinj : InjOn (fun q : Record d => (q.sites : Set (PDE.Vec d)))
      {q ∈ c.recordsOfDate h | (c.cluster q ∩ cube γ.center (3 * c.p.S.r (n + 1))).Nonempty} := by
    intro q hq q' hq' he
    have he' : q.sites = q'.sites := Finset.coe_injective he
    have hd : q.date = q'.date := hq.1.1.trans hq'.1.1.symm
    cases q
    cases q'
    congr
  calc _ = ((fun q : Record d => (q.sites : Set (PDE.Vec d))) ''
        {q ∈ c.recordsOfDate h | (c.cluster q ∩ cube γ.center (3 * c.p.S.r (n + 1))).Nonempty}).encard :=
        (hinj.encard_image).symm
    _ ≤ _ := encard_le_encard hmaps.image_subset
    _ ≤ _ := hU.le
    _ ≤ _ := by exact_mod_cast Nat.le_add_left _ 20

end IsotropicDrift.Construction.RecordsSeal

end
