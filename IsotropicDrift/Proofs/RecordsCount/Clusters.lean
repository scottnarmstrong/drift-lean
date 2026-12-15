/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
import IsotropicDrift.Proofs.UpdateRecords.Items
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `p.records`(ii): diameter and count of the raw clusters (Section 4, Section 13)

For `n + 1 = t`, item `i.upd.clusters` of the proof of `p.update` (Section 11) is part (ii) of
`p.records` together with the count: on `𝒢_t(z)` fewer than `N_{h+8}` raw clusters of each date
`h ∈ [max(0, t-9), t-1]` meet `z + 58 T □₀`. Only the cap event `𝒞_t(z)` of `𝒢_t(z)` is used
(`good_succ`). Both statements follow from `update_record_clusters`, applied to the prefix
restricted to stage `n`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`p.records`(ii), diameter** (Section 13): on `𝒢_t(z)`, every raw cluster of a date
`h ∈ [max(0, t-9), t-1]` meeting `z + 58 T □₀` has diameter at most `A_h`. -/
theorem records_clusters (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∀ z : Fin d → ℤ, good p kit run (n + 1) z ω → ∀ h : ℕ, h ≤ n → n + 1 ≤ h + 9 →
            ∀ S : Set (PDE.Vec d), c.IsRawSites h S →
              (c.clusterSet h S ∩ cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty →
              ∀ y ∈ c.clusterSet h S, ∀ y' ∈ c.clusterSet h S,
                PDE.vecEuclideanNorm (y - y') ≤ c.aRad h := by
  have _ := hd
  refine update_record_clusters.mono ?_
  intro p kit Ω _ P X hu run n hrun hind ω _ c hc z hz h hh hh9 S hS hne y hy y' hy'
  subst hc
  have hC := ((good_succ p kit run n z ω).mp hz).2.2
  obtain ⟨hdiam, -⟩ := hu run n (hrun.restrict (Nat.le_succ n)) (hind n le_rfl) ω z hC h hh
    (by omega)
  obtain ⟨δ, hδ, hle⟩ := hdiam S hS hne
  exact (hle y hy y' hy').trans hδ.le

/-- **`p.records`(ii), count** (Section 13): on `𝒢_t(z)`, `t = n + 1`, fewer than `N_{h+8}` raw
clusters of each date `h ∈ [max(0, t-9), t-1]` meet `z + 58 T □₀`. -/
theorem records_cluster_count (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∀ z : Fin d → ℤ, good p kit run (n + 1) z ω → ∀ h : ℕ, h ≤ n → n + 1 ≤ h + 9 →
            {S : Set (PDE.Vec d) | c.IsRawSites h S ∧
              (c.clusterSet h S ∩ cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty}.encard <
                p.S.capN (h + 8) := by
  have _ := hd
  refine update_record_clusters.mono ?_
  intro p kit Ω _ P X hu run n hrun hind ω _ c hc z hz h hh hh9
  subst hc
  have hC := ((good_succ p kit run n z ω).mp hz).2.2
  exact (hu run n (hrun.restrict (Nat.le_succ n)) (hind n le_rfl) ω z hC h hh (by omega)).2

end IsotropicDrift.Construction
