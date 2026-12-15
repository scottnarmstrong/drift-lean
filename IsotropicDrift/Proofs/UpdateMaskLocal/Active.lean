/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Witness

/-!
# The records active after output `n` (Section 11, Section 13)

"The records active after output `n` are those of date `n` and the owners of the continuing
entries of `𝒫_n`": for `n = m + 1`, a record is active after output `m + 1` iff it has date `m + 1`
or owns a continuing entry of the pending family of the state `m + 1`
(`activeAfter_succ_iff`). At `n = 0` the active records are those of date `0` (`activeAfter_zero`).
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem maskLoc_activeAfter_zero (c : RepairCtx d) : c.activeAfter 0 = c.recordsOfDate 0 := rfl

/-- **The active records** (Section 11). If the pending family of the state `m + 1` is the family
`pendingNext m` of step `m` and the cluster balls of all dates have positive radius, the records
active after output `m + 1` are the records of date `m + 1` and the owners of the continuing
entries of `(c.st (m + 1)).pending`. -/
theorem maskLoc_activeAfter_succ_iff (c : RepairCtx d) {m : ℕ}
    (hrun : (c.st (m + 1)).pending = c.pendingNext m) (hb : ∀ k, 0 < c.bRad k) (q : Record d) :
    q ∈ c.activeAfter (m + 1) ↔ q ∈ c.recordsOfDate (m + 1) ∨
      ∃ e ∈ (c.st (m + 1)).pending, e.kind = PendingKind.cont ∧ e.owner = q := by
  have hact : q ∈ c.activeAfter (m + 1) ↔ q ∈ c.recordsOfDate (m + 1) ∨ q ∈ c.stays m :=
    Iff.rfl
  rw [hact]
  refine or_congr Iff.rfl ⟨fun hq => ?_, ?_⟩
  · obtain ⟨hrec, _, _⟩ := UpdateRecords.activeAfter_record hq.1
    obtain ⟨y, r, hy⟩ := UpdateRecords.IsRecord.exists_leastBall hrec (hb q.date)
    refine ⟨⟨PendingKind.cont, q, y, (2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - q.date)) * r⟩, ?_, rfl, rfl⟩
    rw [hrun]
    exact Or.inl ⟨q, hq, y, r, hy, rfl⟩
  · rintro ⟨e, he, hk, rfl⟩
    rw [hrun] at he
    rcases he with ⟨q', hq', y, r, _, rfl⟩ | ⟨_, _, _, _, q', _, rfl⟩
    · exact hq'
    · exact absurd hk (by simp)

end IsotropicDrift.Construction

end
