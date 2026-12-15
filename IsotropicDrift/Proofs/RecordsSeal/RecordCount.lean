/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
import IsotropicDrift.Proofs.Merge.Enclosing
import Mathlib.Data.Set.Card.Arithmetic

/-!
# `p.records`, step 3: counting the records of the window (Section 13)

The records of dates `h ∈ [t-9, t-5]` whose raw clusters meet a cube `z + 58T□₀` are fewer than
`5 N_{t+3}`: at each date the raw clusters meeting the cube are fewer than `N_{h+8}`
(`records_cluster_count`), and a record is determined by its date and its set of sites.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- The records of the window `[t-9, t-5]` (`t = n + 1`) whose raw clusters meet `E`. -/
abbrev RelRecords (c : RepairCtx d) (n : ℕ) (E : Set (PDE.Vec d)) : Set (Record d) :=
  {q | q ∈ c.recordsOfDate q.date ∧ n + 1 ≤ q.date + 9 ∧ q.date + 5 ≤ n + 1 ∧
    (c.cluster q ∩ E).Nonempty}

/-- **Count of the window records** (Section 13): fewer than `5 N` records of dates in `[t-9, t-5]`
have raw clusters meeting `E`, if the raw clusters of each such date meeting `E` are fewer than
`cap h ≤ N`. -/
theorem recordsSeal_relRecords_ncard_le (c : RepairCtx d) {n : ℕ} {E : Set (PDE.Vec d)} {N : ℕ}
    {cap : ℕ → ℕ} (hn : 8 ≤ n) (hcap : ∀ h, n ≤ h + 8 → h + 5 ≤ n + 1 → cap h ≤ N)
    (hcnt : ∀ h, h ≤ n → n ≤ h + 8 →
      {S | c.IsRawSites h S ∧ (c.clusterSet h S ∩ E).Nonempty}.encard < cap h) :
    (RelRecords c n E).Finite ∧ (RelRecords c n E).ncard ≤ 5 * (N - 1) := by
  classical
  let part : ℕ → Set (Record d) := fun h => {q ∈ RelRecords c n E | q.date = h}
  have hpart : ∀ h ∈ Finset.Icc (n - 8) (n - 4), (part h).Finite ∧ (part h).ncard ≤ N - 1 := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    let U := {S | c.IsRawSites h S ∧ (c.clusterSet h S ∩ E).Nonempty}
    have hU : U.encard < cap h := hcnt h (by omega) (by omega)
    have hUfin : U.Finite := finite_of_encard_le_coe hU.le
    have hUcard : U.ncard ≤ N - 1 := by
      have h' : U.ncard < cap h := by
        rw [← hUfin.cast_ncard_eq] at hU
        exact_mod_cast hU
      have := hcap h (by omega) (by omega)
      omega
    have hmaps : MapsTo (fun q : Record d => (q.sites : Set (PDE.Vec d))) (part h) U := by
      rintro q ⟨⟨⟨-, hrec⟩, -, -, hne⟩, rfl⟩
      exact ⟨hrec.1, hne⟩
    have hinj : InjOn (fun q : Record d => (q.sites : Set (PDE.Vec d))) (part h) := by
      intro q hq q' hq' he
      have he' : q.sites = q'.sites := Finset.coe_injective he
      have hdate : q.date = q'.date := hq.2.trans hq'.2.symm
      cases q
      cases q'
      congr
    have hfin : (part h).Finite := Finite.of_injOn hmaps hinj hUfin
    exact ⟨hfin, (ncard_le_ncard_of_injOn _ hmaps hinj hUfin).trans hUcard⟩
  have hcover : RelRecords c n E ⊆ ⋃ h ∈ Finset.Icc (n - 8) (n - 4), part h := by
    intro q hq
    refine mem_iUnion₂.mpr ⟨q.date, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hq, rfl⟩ <;>
      [have := hq.2.1; have := hq.2.2.1] <;> omega
  have hUfin : (⋃ h ∈ Finset.Icc (n - 8) (n - 4), part h).Finite :=
    (Finset.Icc (n - 8) (n - 4)).finite_toSet.biUnion fun h hh => (hpart h hh).1
  refine ⟨hUfin.subset hcover, ?_⟩
  calc
    _ ≤ (⋃ h ∈ Finset.Icc (n - 8) (n - 4), part h).ncard := ncard_le_ncard hcover hUfin
    _ ≤ ∑ h ∈ Finset.Icc (n - 8) (n - 4), (part h).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _h ∈ Finset.Icc (n - 8) (n - 4), (N - 1) := Finset.sum_le_sum fun h hh => (hpart h hh).2
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (by omega)

end IsotropicDrift.Construction.RecordsSeal

end
