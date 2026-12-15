/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Proofs.UpdateRecords.Cores
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Mask
import IsotropicDrift.Proofs.UpdateRecords.Sizes
import IsotropicDrift.Proofs.ContractionStep.Stopping
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Repair.InputScales

/-!
# `p.update`, Step 4: the records (R1)–(R7) (Section 11)

`r = r_n`, `T = r_{n+1}`, `n` the input stage. `c = RepairCtx.ofRun p (good p kit run) run ω` is
the history of the run at the realization `ω`; `c.mask n` is `𝒫_n^-`, and `c.failureSites h`,
`c.IsRawSites h`, `c.clusterSet h` are the failure sites and raw clusters of date `h`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

open UpdateRecords

variable {d : ℕ}

/-- **(R1)** (Section 11), on every realization: `⋃ 𝒫_n ⊆ 𝒫_n^-`. -/
theorem update_record_pending :
    ForConstructionsK fun p kit _ _ P (X : _ → Realization d) => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d,
        pendingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending ⊆
          (RepairCtx.ofRun p (good p kit run) run ω).mask n :=
  forConstructionsK_of_facts fun _ hF _ _ _ _ _ _ _ hRun hInd ω => r1 hF hRun hInd ω

/-- **(R2)** (Section 11), on every realization and at every date `h ≤ n`: a failure site `x` of
date `h` has an integer point `w`, `|w - x|_∞ ≤ 1/2`, at which `F_h` occurs; the hole of a root
satisfies `D ⊆ B_{1.01 r_D}(x_D) ⊆ w + 2 r_h □₀`; witnesses of sites of distinct raw clusters are
`131 r_h` apart in `ℓ^∞`. -/
theorem update_record_witness :
    ForConstructionsK fun p kit _ _ P (X : _ → Realization d) => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, ∀ h ≤ n,
        let c := RepairCtx.ofRun p (good p kit run) run ω
        (∀ x ∈ c.failureSites h, ∃ w : Fin d → ℤ, dist (latticePoint w) x ≤ 1 / 2 ∧
          failure p run h (good p kit run h) w ω) ∧
        (∀ D ∈ holes p (run.state h ω).labels, ∀ w : Fin d → ℤ,
          dist (latticePoint w) D.rootCenter ≤ 1 / 2 →
          D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) ∧
            eBall D.rootCenter (1.01 * D.rootRadius) ⊆
              cube (latticePoint w) (2 * p.S.r h)) ∧
        ∀ S T : Set (Vec d), c.IsRawSites h S → c.IsRawSites h T → S ≠ T →
          ∀ x ∈ S, ∀ y ∈ T, ∀ w v : Fin d → ℤ, dist (latticePoint w) x ≤ 1 / 2 →
            dist (latticePoint v) y ≤ 1 / 2 →
            131 * p.S.r h ≤ dist (latticePoint w) (latticePoint v) :=
  forConstructionsK_of_facts fun p hF kit _ _ _ _ run _ hRun hInd ω h hh => by
    have hd : 3 ≤ d := hF.dim
    refine ⟨r2_witness hF hRun hInd ω hh, fun D hD w hw => ?_,
      fun S T hS hT hne x hx y hy w v hw hv => ?_⟩
    · have hD' := (holes_at hF hRun hInd ω hh).hole D hD
      exact ⟨hD'.2.2.1, root_ball_subset_witness_cube (three_le_r p.S h) hD'.2.2.2.2.1 hw⟩
    · exact witness_separation (c := RepairCtx.ofRun p (good p kit run) run ω) (h := h)
        (by omega) ((by norm_num : (1 : ℝ) ≤ 3).trans (three_le_r p.S h))
        hS hT hne hx hy hw hv

/-- **(R3)** (Section 11): on `𝒞_{n+1}(z)`, for `h ∈ [max(0, n-8), n]`, each raw cluster of date
`h` meeting `z + 58T□₀` has diameter less than `A_h`, and fewer than `N_{h+8}` such clusters
exist. -/
theorem update_record_clusters :
    ForConstructionsK fun p kit _ _ P (X : _ → Realization d) => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ (ω : Realization d) (z : Fin d → ℤ),
        capEvent p run (n + 1) (fun j _ => good p kit run j) z ω →
        ∀ h ≤ n, n ≤ h + 8 →
          let c := RepairCtx.ofRun p (good p kit run) run ω
          (∀ S : Set (Vec d), c.IsRawSites h S →
            (c.clusterSet h S ∩ cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty →
            ∃ δ < c.aRad h, ∀ y ∈ c.clusterSet h S, ∀ y' ∈ c.clusterSet h S,
              vecEuclideanNorm (y - y') ≤ δ) ∧
          {S : Set (Vec d) | c.IsRawSites h S ∧
            (c.clusterSet h S ∩ cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty}.encard <
              p.S.capN (h + 8) :=
  forConstructionsK_of_facts fun _ hF _ _ _ _ _ _ _ hRun hInd ω z hC _ hh hh8 =>
    r3 hF hRun hInd ω z hC hh hh8

/-- **(R4)** (Section 11), on `𝒢_{n+1}(z)`: every failure site `x` of date `n` in `z + 58T□₀` has
`B_{b_n}(x) ⊆ K_q ⊆ B_q(n+1) ⊆ 𝒫_n^-`, where `q` is a record of date `n`, active after output
`n`. -/
theorem update_record_sites :
    ForConstructionsK fun p kit _ _ P (X : _ → Realization d) => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ (ω : Realization d) (z : Fin d → ℤ), good p kit run (n + 1) z ω →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        ∀ x ∈ c.failureSites n, x ∈ cube (latticePoint z) (58 * p.S.r (n + 1)) →
          ∃ (q : Record d) (B : Set (Vec d)), q ∈ c.recordsOfDate n ∧ q ∈ c.activeAfter n ∧
            x ∈ q.sites ∧ c.IsBase q (n + 1) B ∧ eBall x (c.bRad n) ⊆ c.cluster q ∧
            c.cluster q ⊆ B ∧ B ⊆ c.mask n :=
  forConstructionsK_of_facts fun _ hF _ _ _ _ _ _ _ hRun hInd ω z hG =>
    r4 hF hRun hInd ω z hG

/-- **(R5)** (Section 11), on `𝒢_{n+1}(z)`. Fewer than `9 N_{n+8}` bases of the mask (and
fewer than `9 N_{n+8}` active records owning them) meet `z + 54T□₀`; every base of the mask lies
within `3.2 A_{h_q}` of its cluster, has radius at most `2.2 A_n ≤ s_{ν+1}`, and its incident
holes protrude from it by at most `2.86 r_D ≤ r_n^{1-τ}`. -/
theorem update_record_bases :
    ForConstructionsK fun p kit _ _ P (X : _ → Realization d) => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ (ω : Realization d) (z : Fin d → ℤ), good p kit run (n + 1) z ω →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        {B : Set (Vec d) | (∃ q ∈ c.activeAfter n, c.IsBase q (n + 1) B) ∧
          (B ∩ cube (latticePoint z) (54 * p.S.r (n + 1))).Nonempty}.encard <
            ((9 * p.S.capN (n + 8) : ℕ) : ℕ∞) ∧
        {q ∈ c.activeAfter n | ∃ B, c.IsBase q (n + 1) B ∧
          (B ∩ cube (latticePoint z) (54 * p.S.r (n + 1))).Nonempty}.encard <
            ((9 * p.S.capN (n + 8) : ℕ) : ℕ∞) ∧
        (∀ q ∈ c.activeAfter n, ∀ B, c.IsBase q (n + 1) B →
          (∃ (y : Vec d) (ρ : ℝ), B = eBall y ρ ∧ 0 ≤ ρ ∧ ρ ≤ 2.2 * c.aRad n) ∧
          (∀ u ∈ B, ∀ k ∈ c.cluster q, vecEuclideanNorm (u - k) ≤ 3.2 * c.aRad q.date) ∧
          ∀ D ∈ c.holes n, (eBall D.rootCenter (1.85 * D.rootRadius) ∩ B).Nonempty →
            (∀ x ∈ D.carrier, ∃ u ∈ B, vecEuclideanNorm (x - u) ≤ 2.86 * D.rootRadius) ∧
              2.86 * D.rootRadius ≤ p.S.r n ^ (1 - p.K.tau p.α)) ∧
        ∀ ν : ℕ, 2.2 * c.aRad n ≤ substepScale p n (ν + 1) :=
  forConstructionsK_of_facts fun p hF kit _ _ _ _ run n hRun hInd ω z hG => by
    have hd : 3 ≤ d := hF.dim
    have hd0 : 0 < d := by omega
    let c := RepairCtx.ofRun p (good p kit run) run ω
    have hb (h : ℕ) : 0 < c.bRad h := bRad_pos c hd0 h (hierarchy_radius_pos p.S h)
    have hC := ((good_succ p kit run n z ω).mp hG).2.2
    have hrec := meeting_records_encard_lt (c := c) (n := n) (z := z)
      (T := p.S.r (n + 1)) (N := p.S.capN (n + 8)) (cap := fun h => p.S.capN (h + 8)) hd0
      (hierarchy_radius_pos p.S _) (capN_pos hd p.S _) hb
      (fun h hh => capN_monotone p.S (by omega))
      (fun h hh => (cluster_sizes c hd hF.cap hF.base hh).2.1)
      (fun h hh hh8 => (r3 hF hRun hInd ω z hC hh hh8).2)
    refine ⟨(meeting_bases_encard_le hd0 hb).trans_lt hrec, hrec, fun q hq B hB => ?_,
      fun ν => base_le_substepScale c hd hF.cap hF.base n ν⟩
    refine ⟨?_, fun u hu k hk => base_near_cluster hd0 hq (hb _) hB hu hk,
      fun D hD hne => ?_⟩
    · obtain ⟨y, r, hy, rfl⟩ := hB
      have h := base_radius_le hd0 hq (hb _) hy
      refine ⟨y, _, rfl, h.2.1, h.1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
      exact c.aRad_mono (activeAfter_record hq).2.1
    · have hD' := (holes_at hF hRun hInd ω le_rfl).hole D hD
      refine ⟨fun x hx => hole_protrusion hD'.2.2.1 hne hx, ?_⟩
      exact (mul_le_mul_of_nonneg_left hD'.2.2.2.2.2.1 (by norm_num)).trans
        (hole_protrusion_le p.S hF.base hF.const n)

/-- **(R6)** (Section 11), on `𝒢_{n+1}(z)`: an integer point `w ∈ z + 57T□₀` with
`B_{b_n}(w) ⊄ 𝒫_n^-` is good at date `n`. -/
theorem update_record_good :
    ForConstructionsK fun p kit _ _ P (X : _ → Realization d) => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ (ω : Realization d) (z : Fin d → ℤ), good p kit run (n + 1) z ω →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        ∀ w : Fin d → ℤ, latticePoint w ∈ cube (latticePoint z) (57 * p.S.r (n + 1)) →
          ¬ eBall (latticePoint w) (c.bRad n) ⊆ c.mask n → good p kit run n w ω :=
  forConstructionsK_of_facts fun _ hF _ _ _ _ _ _ _ hRun hInd ω z hG =>
    r6 hF hRun hInd ω z hG

/-- **(R7)** (Section 11), on `𝒢_{n+1}(z)`: a hole `D ∈ 𝒟_n` meeting `z + 56T□₀` and missing
`𝒫_n^-` is selected. -/
theorem update_record_selected :
    ForConstructionsK fun p kit _ _ P (X : _ → Realization d) => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ (ω : Realization d) (z : Fin d → ℤ), good p kit run (n + 1) z ω →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        ∀ D ∈ holes p (run.state n ω).labels,
          (D.carrier ∩ cube (latticePoint z) (56 * p.S.r (n + 1))).Nonempty →
          Disjoint D.carrier (c.mask n) →
          IsSelectedHole p n (c.mask n) (run.state n ω) ω D :=
  forConstructionsK_of_facts fun _ hF _ _ _ _ _ _ _ hRun hInd ω z hG =>
    r7 hF hRun hInd ω z hG

end IsotropicDrift.Construction
