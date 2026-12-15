/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RecordsSeal.ThetaFacts
import IsotropicDrift.Proofs.RepairConseq.MergeAncestry
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Pending
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.InductionStep.EventsLocal

/-!
# `p.records`, step 6: `supp θ_γ` meets `W_γ^ext` only off `𝒫_n^-` (Section 13)

Let `γ` be a group and `y ∈ B_{4 r̂_α}(x_α) ∩ W_γ^ext` with `α ∈ γ`, and suppose `y ∈ I_n(B_q(t))` for a
record `q` active after output `n`. If `h_q ≥ t - 4`, then `q` vetoes `α`, which the group excludes.
If `h_q ≤ t - 5`, then `I_n(B_q(t))` lies in a core `c` (`recordsSeal_record_in_core`) which lies in
a candidate `α'` (no rejection); if `c` is a core of `γ` then `y ∉ W_γ^ext`, and otherwise
`α' ≠ α` contradicts the isolation of the candidates.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

open IsotropicDrift.Construction.UpdateRecords

variable {d : ℕ}

/-- The candidates of a group are qualifying, unvetoed, and their balls lie in the group (Section 13). -/
theorem recordsSeal_group_ancestor (c : RepairCtx d) {n : ℕ} {u : ℝ}
    (hin : IsMergeInput u (c.groupInputs (c.activeAfter n) n))
    {γ : GroupBall d} (hγ : γ ∈ c.groups (c.activeAfter n) n) {α : CandBall d}
    (hα : α ∈ γ.ancestry) :
    α ∈ c.candidates (c.activeAfter n) n ∧ Qualifies n α ∧ (¬ ∃ q, c.Vetoes (c.activeAfter n) n q α) := by
  obtain ⟨B, ⟨-, a', ha', hq, hnv, rfl⟩, htag, -⟩ :=
    mergeOutput_ancestral_ball (by norm_num : (1 : ℝ) ≤ 4) hin hγ hα
  change α ∈ ({a'} : Set (CandBall d)) at htag
  obtain rfl := mem_singleton_iff.mp htag
  exact ⟨ha', hq, hnv⟩

/-- **`supp θ_γ ∩ W_γ^ext` misses `𝒫_n^-`** (Section 13). -/
theorem recordsSeal_theta_off_mask (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ} {T : ℝ}
    {γ : GroupBall d}
    (hgrp : ∀ α ∈ γ.ancestry, α ∈ c.candidates (c.activeAfter n) n ∧ Qualifies n α ∧
      ¬ ∃ q, c.Vetoes (c.activeAfter n) n q α)
    (hphi : ∀ α ∈ γ.ancestry, ∀ x, c.phi n α x ≠ 0 →
      x ∈ eBall α.center (4 * (cRad d * α.radius)))
    (hW : ∀ x ∈ coreExterior γ, x ∈ cube (latticePoint z) (34 * T)) (hT : 0 < T)
    (hRcore : ∀ q ∈ c.activeAfter n, n + 1 ≤ q.date + 9 → q.date + 5 ≤ n + 1 →
      ∀ B, c.IsBase q (n + 1) B → (c.regionAt n B ∩ cube (latticePoint z) (36 * T)).Nonempty →
        ∃ co ∈ c.cores (c.activeAfter n) n, Sum.inl q ∈ co.ancestry ∧
          c.regionAt n B ⊆ co.carrier)
    (hcand : ∀ co ∈ c.cores (c.activeAfter n) n,
      (co.carrier ∩ cube (latticePoint z) (36 * T)).Nonempty →
        ∃ α' ∈ c.candidates (c.activeAfter n) n, co ∈ α'.ancestry)
    (hcsub : ∀ α' ∈ c.candidates (c.activeAfter n) n, ∀ co ∈ α'.ancestry,
      co.carrier ⊆ α'.carrier)
    (hpos : ∀ α ∈ c.candidates (c.activeAfter n) n, 0 < α.radius)
    (hiso : ∀ α ∈ c.candidates (c.activeAfter n) n, ∀ α' ∈ c.candidates (c.activeAfter n) n,
      α ≠ α' → c.p.K.rSep * (α.radius + α'.radius) <
        vecEuclideanNorm (α.center - α'.center))
    (hrSep : 4 * cRad d ≤ c.p.K.rSep) (hcRad : 1 ≤ cRad d) :
    ∀ x ∈ coreExterior γ, c.theta n γ x ≠ 0 → x ∉ c.mask n := by
  intro x hxW hθ hxm
  obtain ⟨α, hα, hφ⟩ := recordsSeal_theta_ne_zero c n γ x hθ
  have hx4 := hphi α hα x hφ
  obtain ⟨hαc, -, hnv⟩ := hgrp α hα
  obtain ⟨q, hq, B, hB, hxB⟩ := hxm
  have hqr := activeAfter_record hq
  have hx36 : x ∈ cube (latticePoint z) (36 * T) :=
    cube_subset_cube_of_le _ (by linarith only [hT]) (hW x hxW)
  have hrh : 0 ≤ cRad d * α.radius := mul_nonneg (by linarith only [hcRad]) (hpos α hαc).le
  by_cases hrec : n + 1 ≤ q.date + 4
  · refine hnv ⟨q, hq, hrec, B, hB, ⟨x, hxB, ?_⟩⟩
    refine Or.inl ?_
    have : vecEuclideanNorm (x - α.center) < 4 * (cRad d * α.radius) := hx4
    change vecEuclideanNorm (x - α.center) < 6 * (cRad d * α.radius)
    linarith only [this, hrh]
  · obtain ⟨co, hco, hqco, hsub⟩ := hRcore q hq (by have := hqr.2.2; omega) (by omega) B hB
      ⟨x, hxB, hx36⟩
    have hxco : x ∈ co.carrier := hsub hxB
    obtain ⟨α', hα', hcoα'⟩ := hcand co hco ⟨x, hxco, hx36⟩
    by_cases hcoγ : co ∈ groupCores γ
    · exact hxW.2 (mem_iUnion₂.mpr ⟨co, hcoγ, hxco⟩)
    · have hne : α ≠ α' := by
        intro h
        subst h
        exact hcoγ (mem_iUnion₂.mpr ⟨α, hα, hcoα'⟩)
      have hxα' : x ∈ α'.carrier := hcsub α' hα' co hcoα' hxco
      have h1 : vecEuclideanNorm (x - α'.center) ≤ α'.radius := hxα'
      have h2 : vecEuclideanNorm (x - α.center) < 4 * (cRad d * α.radius) := hx4
      have hiso' := hiso α hαc α' hα' hne
      have htri := norm_sub_triangle α.center x α'.center
      rw [vecEuclideanNorm_sub_comm α.center x] at htri
      have hp := (hpos α hαc)
      have hp' := hpos α' hα'
      have hs1 : 4 * (cRad d * α.radius) ≤ c.p.K.rSep * α.radius := by nlinarith only [hrSep, hp]
      have hs2 : α'.radius ≤ c.p.K.rSep * α'.radius := by
        nlinarith only [hrSep, hcRad, hp', show (0 : ℝ) ≤ cRad d by linarith only [hcRad]]
      nlinarith only [htri, h1, h2, hiso', hs1, hs2]

end IsotropicDrift.Construction.RecordsSeal

end
