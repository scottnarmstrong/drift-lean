/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Proofs.RecordsLocal.LocalGeometry
import IsotropicDrift.Proofs.RecordsLocalFields.Agree
import IsotropicDrift.Proofs.RecordsLocalFields.Cutoffs
import IsotropicDrift.Proofs.Moments1.CoreHitContact

/-!
# The contact observables are determined by the data near the cube (Section 14)

If the histories of two realizations agree near an open set `U` (`RecordsAgree`), the groups
admitted at step `n` whose repair balls meet a closed unit cube contained in `U` are the same, so
the contact event, the number of contact cores and (given the geometry `E_j ⊆ 𝒲_j`) the core hit
event agree.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The admitted groups whose repair balls meet a subset of `U` are the same for both histories. -/
theorem RecordsAgree.admitted_meets_iff {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n : ℕ}
    (A : RecordsAgree c c' U n) {K : Set (PDE.Vec d)} (hK : K ⊆ U) (γ : GroupBall d) :
    (γ ∈ c.admitted n ∧ (K ∩ repairBall γ).Nonempty) ↔
      (γ ∈ c'.admitted n ∧ (K ∩ repairBall γ).Nonempty) := by
  have key : ∀ {c c' : RepairCtx d} (A : RecordsAgree c c' U n), γ ∈ c.admitted n →
      (K ∩ repairBall γ).Nonempty → γ ∈ c'.admitted n := by
    intro c c' A hγ hm
    have hn : 8 ≤ n := by
      have := hγ.1
      omega
    obtain ⟨x, hxK, hxγ⟩ := hm
    exact A.reclocF_admitted hn hγ ⟨x, hxγ, hK hxK⟩
  exact ⟨fun h => ⟨key A h.1 h.2, h.2⟩, fun h => ⟨key A.symm h.1 h.2, h.2⟩⟩

/-- The contact groups of the cube `K ⊆ U` are the same for both histories. -/
theorem RecordsAgree.contact_groups_eq {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n : ℕ}
    (A : RecordsAgree c c' U n) {K : Set (PDE.Vec d)} (hK : K ⊆ U) :
    {γ ∈ c.admitted n | (K ∩ repairBall γ).Nonempty} =
      {γ ∈ c'.admitted n | (K ∩ repairBall γ).Nonempty} :=
  Set.ext fun γ => A.admitted_meets_iff hK γ

/-- The core hit event of a cube `K ⊆ U` is the same for both histories, provided a core of an
admitted group hitting `K` forces the repair ball of the group to meet `K` (`E_j ⊆ 𝒲_j`). -/
theorem RecordsAgree.core_hit_iff {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n : ℕ}
    (A : RecordsAgree c c' U n) {K : Set (PDE.Vec d)} (hK : K ⊆ U) {s : ℝ}
    (hgeo : ∀ γ ∈ c.admitted n, ∀ co ∈ groupCores γ,
      (K ∩ eBall co.center (s * co.radius)).Nonempty → (K ∩ repairBall γ).Nonempty)
    (hgeo' : ∀ γ ∈ c'.admitted n, ∀ co ∈ groupCores γ,
      (K ∩ eBall co.center (s * co.radius)).Nonempty → (K ∩ repairBall γ).Nonempty) :
    (∃ γ ∈ c.admitted n, ∃ co ∈ groupCores γ, (K ∩ eBall co.center (s * co.radius)).Nonempty) ↔
      ∃ γ ∈ c'.admitted n, ∃ co ∈ groupCores γ, (K ∩ eBall co.center (s * co.radius)).Nonempty := by
  constructor
  · rintro ⟨γ, hγ, co, hco, hhit⟩
    exact ⟨γ, ((A.admitted_meets_iff hK γ).mp ⟨hγ, hgeo γ hγ co hco hhit⟩).1, co, hco, hhit⟩
  · rintro ⟨γ, hγ, co, hco, hhit⟩
    exact ⟨γ, ((A.admitted_meets_iff hK γ).mpr ⟨hγ, hgeo' γ hγ co hco hhit⟩).1, co, hco, hhit⟩

/-- A core hit of a set `K` by a core of an admitted group forces the repair ball of the group to
meet `K` (`E_j ⊆ 𝒲_j`, Section 14), for the same group. -/
theorem core_hit_meets_repairBall (hd : 0 < d) (c : RepairCtx d) (n : ℕ)
    (hH : IsAdmissibleHierarchy c.p.S (n + 1) (c.nextLabels n))
    (hbase : 500 ≤ c.p.S.r n ^ (0.2 * c.p.K.tau c.p.α))
    (hhat : c.p.S.r n ^ (-(2.25 * c.p.K.tau c.p.α)) < c.p.S.bigL n ^ (-(1 / 4 : ℝ)))
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) {co : CoreBall d} (hco : co ∈ groupCores γ)
    {K : Set (PDE.Vec d)} (hit : (K ∩ eBall co.center (3.65 * co.radius)).Nonempty) :
    (K ∩ repairBall γ).Nonempty := by
  obtain ⟨ξ, hξ, hcoξ⟩ := mem_iUnion₂.mp hco
  obtain ⟨q, hq, hq'⟩ := hit
  have hq'' : PDE.vecEuclideanNorm (q - co.center) < 3.65 * co.radius := hq'
  have hpos : 0 < co.radius := by
    have h0 := PDE.vecEuclideanNorm_nonneg (q - co.center)
    linarith only [h0, hq'']
  obtain ⟨hin, hout⟩ := core_hit_geometry hd c n hH hbase hhat hγ hξ hcoξ hpos
  refine ⟨q, hq, hout (hin ?_)⟩
  change PDE.vecEuclideanNorm (q - co.center) ≤ 3.7 * co.radius
  linarith only [hq'', hpos]

end IsotropicDrift.Construction

end
