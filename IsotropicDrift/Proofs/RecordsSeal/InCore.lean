/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Proofs.RecordsSeal.MergeData
import IsotropicDrift.Proofs.RecordsSeal.CoreChain
import IsotropicDrift.Proofs.RecordsSeal.NoRejRecords
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.RecordsSeal.Geom
import IsotropicDrift.Proofs.UpdateRecords.Mask
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.InductionStep.EventsLocal

/-!
# `p.records`, step 4: a record lies in a core (Section 13)

A record `q` of a date in `[t-9, t-5]` active after output `n` whose `I_n(B_q(t))` meets
`z + 36T□₀` lies in a core `c` with `I_n(B_q(t)) ⊆ c`: the ball `B̄_{2.3 r'_q}(y_q)` of the record is
retained in the merge of records and in every absorption round (`recordsSeal_chain`); a hole
incident to `B_q(t)` with root label of generation `k ≥ n-3` lies in the ball of its label, joined to the
current ball in round `k`, and a hole with root label of generation `k ≤ n-4` lies in
`B̄_{2.3 r'_q}(y_q)` by the windows.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

open IsotropicDrift.Construction.UpdateRecords

variable {d : ℕ}

/-- The facts on the holes of `ℋ_n` used for the records in cores: roots, the size of the
protrusion, and the windows for the labels of generations `≤ n - 4` (Section 13). -/
structure HoleData (c : RepairCtx d) (n : ℕ) (T : ℝ) : Prop where
  hroots : ∀ D ∈ c.holes n, D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) ∧
    ∃ β ∈ (c.st n).labels, D.rootCenter = β.center ∧ D.rootRadius = 3 * (cRad d * β.radius)
  hsmall : ∀ D ∈ c.holes n, 2.86 * D.rootRadius ≤ T / 10
  hgen : ∀ β ∈ (c.st n).labels, 9 ≤ β.generation ∧ β.generation ≤ n
  hold : ∀ β ∈ (c.st n).labels, β.generation + 4 ≤ n →
    2.86 * (3 * (cRad d * β.radius)) ≤ 0.11 * c.bRad (n - 8)

/-- **A record lies in a core** (Section 13). -/
theorem recordsSeal_record_in_core (hd : 0 < d) (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ}
    {u T : ℝ} {N : ℕ} (H : MergeData c n z u T N) (HD : HoleData c n T)
    {q : Record d} (hq : q ∈ c.activeAfter n) (h1 : n + 1 ≤ q.date + 9)
    (h2 : q.date + 5 ≤ n + 1) {B : Set (Vec d)} (hB : c.IsBase q (n + 1) B)
    (hmeet : (c.regionAt n B ∩ cube (latticePoint z) (36 * T)).Nonempty) :
    ∃ co ∈ c.cores (c.activeAfter n) n, Sum.inl q ∈ co.ancestry ∧ c.regionAt n B ⊆ co.carrier := by
  classical
  obtain ⟨y, r, hy, rfl⟩ := hB
  have hqr := activeAfter_record hq
  have hbq := H.hb q.date
  have hrad := base_radius_le hd hq hbq hy
  have hbr : c.bRad q.date ≤ r := IsRecord.bRad_le_radius hd hqr.1 hbq hy
  have hr0 : 0 ≤ r := hbq.le.trans hbr
  set bq : CoreBall d := ⟨y, 2.3 * r, 1, {Sum.inl q}⟩ with hbq_def
  have hbqF : bq ∈ c.coreInputs (c.activeAfter n) n := ⟨q, hq, h1, h2, y, r, hy, rfl⟩
  -- the base lies in the ball of the record
  have hBsub : eBall y ((2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r) ⊆ bq.carrier := by
    intro x hx
    have hx' : vecEuclideanNorm (x - y) < (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r := hx
    have h₂ : (n : ℝ) + 1 ≤ q.date + 9 := by exact_mod_cast h1
    have hf : 2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date) ≤ 2.3 := by push_cast; linarith only [h₂]
    change vecEuclideanNorm (x - y) ≤ 2.3 * r
    nlinarith only [hx', hf, hr0]
  -- the ball of the record meets `Y`
  have hT := H.hT
  obtain ⟨p, hpI, hpz⟩ := hmeet
  have hbqY : (bq.carrier ∩ cube (latticePoint z) (40 * T)).Nonempty := by
    simp only [RepairCtx.regionAt, region, mem_union, mem_iUnion, exists_prop] at hpI
    rcases hpI with hpB | ⟨D, hD, hne, hpD⟩
    · exact ⟨p, hBsub hpB, cube_subset_cube_of_le _ (by linarith only [hT]) hpz⟩
    · obtain ⟨hDsub, -⟩ := HD.hroots D hD
      obtain ⟨u', hu'B, hu'⟩ := hole_protrusion hDsub hne hpD
      have hsm := HD.hsmall D hD
      have hu'z := recordsSeal_mem_cube_of_near (by linarith only [hT]) hpz
        (show vecEuclideanNorm (u' - p) ≤ T / 10 by
          rw [vecEuclideanNorm_sub_comm]; linarith only [hu', hsm])
      exact ⟨u', hBsub hu'B, cube_subset_cube_of_le _ (by linarith only [hT]) hu'z⟩
  obtain ⟨M, hM, hMsub, hManc⟩ := recordsSeal_coreInputs_retained c H.hT H.hn H.hb H.hA H.hIn
    H.hs0 H.hNW0 H.hcap H.hcnt hbqF hbqY
  have hM0 : M ∈ c.coresAfter (c.activeAfter n) n 0 := hM
  have hMY : (M.carrier ∩ cube (latticePoint z) (40 * T)).Nonempty :=
    hbqY.mono (inter_subset_inter_left _ hMsub)
  obtain ⟨b, hb, hbsub, hbanc, hlabs⟩ := recordsSeal_chain c (T := T) (Rw := 40 * T) H.hn H.hu H.hA
    H.hb H.hIn H.hH H.hLabel H.hlab (by linarith only [hT]) H.hc1 H.hc2 H.hNW H.hcap H.hcapL
    H.hcnt hM0 hMY _ le_rfl
  refine ⟨b, hb, hbanc (hManc (by rw [hbq_def]; exact mem_singleton _)), ?_⟩
  have hBb : bq.carrier ⊆ b.carrier := hMsub.trans hbsub
  intro x hx
  simp only [RepairCtx.regionAt, region, mem_union, mem_iUnion, exists_prop] at hx
  rcases hx with hxB | ⟨D, hD, hne, hxD⟩
  · exact hBb (hBsub hxB)
  · obtain ⟨hDsub, β, hβ, hcen, hroot⟩ := HD.hroots D hD
    obtain ⟨hgen9, hgenn⟩ := HD.hgen β hβ
    have hβr : 0 < β.radius := (H.hH.1.1 β hβ).1
    have hcr : 0 ≤ cRad d * β.radius := mul_nonneg (cRad_pos d).le hβr.le
    by_cases hold : n < β.generation + 4
    · -- the label of the root is absorbed in a round
      obtain ⟨u', hu'D, hu'B⟩ := hne
      have hmaxle : max 9 (n - 3) ≤ β.generation := by omega
      have hj : β.generation - max 9 (n - 3) < n + 1 - max 9 (n - 3) := by omega
      have hk : β.generation = max 9 (n - 3) + (β.generation - max 9 (n - 3)) := by omega
      have hLB : ∀ w, vecEuclideanNorm (w - β.center) ≤ 6 * (cRad d * β.radius) →
          w ∈ (RepairCtx.labelBall β).carrier := fun w hw => hw
      have hu'L : u' ∈ (RepairCtx.labelBall β).carrier := by
        apply hLB
        have : vecEuclideanNorm (u' - D.rootCenter) < 1.85 * D.rootRadius := hu'D
        rw [hcen, hroot] at this
        linarith only [this, hcr]
      obtain ⟨hsubL, -⟩ := hlabs _ hj β hβ hk ⟨u', hu'L, hMsub (hBsub hu'B)⟩
      refine hsubL (hLB x ?_)
      have : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius := hDsub hxD
      rw [hcen, hroot] at this
      linarith only [this, hcr]
    · -- an old label: the hole lies in the ball of the record
      obtain ⟨u', hu'B, hu'⟩ := hole_protrusion hDsub hne hxD
      have hu'y : vecEuclideanNorm (u' - y) <
          (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r := hu'B
      have h₂ : (n : ℝ) + 1 ≤ q.date + 9 := by exact_mod_cast h1
      have hf : 2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date) ≤ 2.19 := by
        push_cast; linarith only [h₂]
      have hold' := HD.hold β hβ (by omega)
      have hmono : c.bRad (n - 8) ≤ c.bRad q.date := by
        unfold RepairCtx.bRad
        exact mul_le_mul_of_nonneg_left (hierarchy_radius_mono c.p.S (by omega)) (by positivity)
      have hbr' : c.bRad q.date ≤ r := hbr
      have htri := norm_sub_triangle x u' y
      have hroot' : 2.86 * D.rootRadius = 2.86 * (3 * (cRad d * β.radius)) := by rw [hroot]
      refine hBb ?_
      change vecEuclideanNorm (x - y) ≤ 2.3 * r
      nlinarith only [htri, hu', hu'y, hf, hold', hmono, hbr', hr0, hroot']

end IsotropicDrift.Construction.RecordsSeal

end
