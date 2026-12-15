/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMaskLocal.Holes
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.RecordsLocal.LocalRecords
import IsotropicDrift.Proofs.ContractionStep.Stopping

/-!
# Records and active records near a set under `MaskAgree` (Section 11, Section 13)

With `u_n = √d N_{n+8} r_n` one has `A_h ≤ 262 u_n`, `b_h ≤ 66 u_n` and `r_h ≤ u_n` for `h ≤ n`.
A record whose raw cluster comes within `s` of `W`, `s + 400 u_n ≤ R`, is a record of both
histories, and so is a record active after output `n`. The proofs follow `RecordsAgree`
(`RecordsLocal/LocalRecords`) with an explicit reach `R` in place of `3 r_{n+1}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The unit `u_n = √d N_{n+8} r_n` of the reach of the records of step `n`. -/
@[expose] noncomputable def RepairCtx.maskUnit (c : RepairCtx d) (n : ℕ) : ℝ :=
  Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n

namespace MaskAgree

variable {c c' : RepairCtx d} {W : Set (PDE.Vec d)} {R : ℝ} {n h : ℕ} (A : MaskAgree c c' W R n)

include A

theorem maskUnit_pos : 0 < c.maskUnit n := by
  have hd := A.dim
  have hN : (1 : ℝ) ≤ c.p.S.capN (n + 8) := by
    exact_mod_cast Nat.succ_le_of_lt (capN_pos hd c.p.S (n + 8))
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have := hierarchy_radius_pos c.p.S n
  unfold RepairCtx.maskUnit
  positivity

theorem aRad_le_unit (hh : h ≤ n) : c.aRad h ≤ 262 * c.maskUnit n := by
  have hd := A.dim
  have hr := hierarchy_radius_pos c.p.S h
  have hs : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hNh : (c.p.S.capN (h + 8) : ℝ) ≤ c.p.S.capN (n + 8) :=
    Nat.cast_le.mpr (UpdateRecords.capN_monotone c.p.S (by omega))
  unfold RepairCtx.aRad RepairCtx.maskUnit
  rw [show 262 * (Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n) =
    262 * Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hNh (by positivity))
    (hierarchy_radius_mono c.p.S hh) hr.le (by positivity)

theorem unit_ge_radius (hh : h ≤ n) : c.p.S.r h ≤ c.maskUnit n := by
  have hd := A.dim
  have hN : (1 : ℝ) ≤ c.p.S.capN (n + 8) := by
    exact_mod_cast Nat.succ_le_of_lt (capN_pos hd c.p.S (n + 8))
  have hsq : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (by omega : 1 ≤ d)
  have hrn := hierarchy_radius_pos c.p.S n
  refine (hierarchy_radius_mono c.p.S hh).trans ?_
  unfold RepairCtx.maskUnit
  have h1 : 1 ≤ Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) := one_le_mul_of_one_le_of_one_le hsq hN
  exact le_mul_of_one_le_left hrn.le h1

theorem bRad_le_unit (hh : h ≤ n) : c.bRad h ≤ 66 * c.maskUnit n := by
  have hs : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hrn := hierarchy_radius_pos c.p.S n
  have hN : (1 : ℝ) ≤ c.p.S.capN (n + 8) := by
    exact_mod_cast Nat.succ_le_of_lt (capN_pos A.dim c.p.S (n + 8))
  have h3 : c.p.S.r n ≤ (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n :=
    le_mul_of_one_le_left hrn.le hN
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 66 * Real.sqrt d)
  unfold RepairCtx.bRad RepairCtx.maskUnit
  calc 66 * Real.sqrt d * c.p.S.r h ≤ 66 * Real.sqrt d * c.p.S.r n :=
        mul_le_mul_of_nonneg_left (hierarchy_radius_mono c.p.S hh) (by positivity)
    _ ≤ 66 * Real.sqrt d * ((c.p.S.capN (n + 8) : ℝ) * c.p.S.r n) := h4
    _ = 66 * (Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n) := by ring

theorem bRad_pos_of (k : ℕ) : 0 < c.bRad k :=
  UpdateRecords.bRad_pos c (lt_of_lt_of_le (by norm_num) A.dim) k
    (hierarchy_radius_pos c.p.S k)

/-- A record of date `h ≤ n` whose raw cluster comes within `s` of `W`, `s + 400 u_n ≤ R`, is a
record of both histories. -/
theorem isRecord_transfer {q : Record d} (hq : q.date ≤ n) (hrec : c.IsRecord q) {s : ℝ}
    {p₀ : PDE.Vec d} (hp : p₀ ∈ c.cluster q) (hnear : RecNear W s p₀)
    (hs : s + 400 * c.maskUnit n ≤ R) : c'.IsRecord q := by
  have hu := A.maskUnit_pos
  have hA := A.aRad_le_unit hq
  have hB := A.bRad_le_unit hq
  have hrr := A.unit_ge_radius hq
  have hbpos := A.bRad_pos_of q.date
  have hsite (x : PDE.Vec d) (hx : x ∈ (q.sites : Set (PDE.Vec d))) :
      RecNear W (s + c.aRad q.date) x := by
    have hxc : x ∈ c.cluster q := UpdateRecords.eBall_subset_clusterSet hx
      (UpdateRecords.mem_eBall_self hbpos)
    exact hnear.step (hrec.2 x hxc p₀ hp) le_rfl
  have hsite' (x : PDE.Vec d) (hx : x ∈ (q.sites : Set (PDE.Vec d))) :
      RecNear W (s + 262 * c.maskUnit n) x :=
    (hsite x hx).mono (by linarith only [hA])
  have hnext (a b : PDE.Vec d) (ha : a ∈ (q.sites : Set (PDE.Vec d)))
      (hab : PDE.vecEuclideanNorm (a - b) < 2 * c.bRad q.date) :
      RecNear W (s + 262 * c.maskUnit n + 132 * c.maskUnit n) b := by
    refine (hsite a ha).step (ρ := 2 * c.bRad q.date) ?_ (by linarith only [hA, hB])
    rw [PDE.vecEuclideanNorm_sub_comm]
    exact hab.le
  refine ⟨?_, fun y hy y' hy' => ?_⟩
  swap
  · rw [A.recCluster_eq] at hy hy'
    rw [A.recARad_eq]
    exact hrec.2 y hy y' hy'
  obtain ⟨x₀, hx₀, hS⟩ := hrec.1
  have hx₀S : x₀ ∈ (q.sites : Set (PDE.Vec d)) := by
    rw [hS]
    exact Relation.ReflTransGen.refl
  have hx₀' : x₀ ∈ c'.failureSites q.date := A.failure_mem hq hx₀ (hsite' x₀ hx₀S) (by linarith only [hs, hrr, hu])
  refine ⟨x₀, hx₀', Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
  · rw [hS] at hx
    change Relation.ReflTransGen _ x₀ x at hx ⊢
    induction hx with
    | refl => exact .refl
    | @tail a b hab step ih =>
      have haS : a ∈ (q.sites : Set (PDE.Vec d)) := by
        rw [hS]
        exact hab
      have hbS : b ∈ (q.sites : Set (PDE.Vec d)) := by
        rw [hS]
        exact hab.tail step
      refine ih.tail ⟨A.failure_mem hq step.1 (hsite' a haS) (by linarith only [hs, hrr, hu]),
        A.failure_mem hq step.2.1 (hsite' b hbS) (by linarith only [hs, hrr, hu]), ?_⟩
      rw [A.recBRad_eq]
      exact step.2.2
  · change Relation.ReflTransGen _ x₀ x at hx
    induction hx with
    | refl => exact hx₀S
    | @tail a b _ step ih =>
      have hab : PDE.vecEuclideanNorm (a - b) < 2 * c.bRad q.date := by
        have h := step.2.2
        rwa [A.recBRad_eq] at h
      have hb : b ∈ c.failureSites q.date := by
        refine A.symm.failure_mem hq step.2.1 (hnext a b ih hab) ?_
        rw [A.radius_eq]
        linarith only [hs, hrr, hu]
      have ha : a ∈ c.failureSites q.date := by
        have haS := ih
        rw [hS] at haS
        change Relation.ReflTransGen _ x₀ a at haS
        cases haS with
        | refl => exact hx₀
        | tail _ h => exact h.2.1
      have haS := ih
      rw [hS] at haS ⊢
      exact Relation.ReflTransGen.tail haS ⟨ha, hb, hab⟩

theorem recordsOfDate_transfer (hh : h ≤ n) {q : Record d} (hq : q ∈ c.recordsOfDate h)
    {s : ℝ} {p₀ : PDE.Vec d} (hp : p₀ ∈ c.cluster q) (hnear : RecNear W s p₀)
    (hs : s + 400 * c.maskUnit n ≤ R) : q ∈ c'.recordsOfDate h :=
  ⟨hq.1, A.isRecord_transfer (hq.1.le.trans hh) hq.2 hp hnear hs⟩

/-- A record active after output `n` whose raw cluster comes within `s` of `W`,
`s + 400 u_n ≤ R`, is active after output `n` in both histories. -/
theorem active_transfer {q : Record d} (hq : q ∈ c.activeAfter n) {s : ℝ} {p₀ : PDE.Vec d}
    (hp : p₀ ∈ c.cluster q) (hnear : RecNear W s p₀) (hs : s + 400 * c.maskUnit n ≤ R) :
    q ∈ c'.activeAfter n := by
  have hu := A.maskUnit_pos
  have hdate (m : ℕ) (hm : m ≤ n) (hqm : q ∈ c.recordsOfDate m) : q ∈ c'.activeAfter m :=
    UpdateRecords.mem_activeAfter_of_date (A.recordsOfDate_transfer hm hqm hp hnear hs)
  cases n with
  | zero => exact hdate 0 le_rfl hq
  | succ m =>
    rcases (show q ∈ c.recordsOfDate (m + 1) ∨ q ∈ c.stays m from hq) with hq' | hstay
    · exact hdate (m + 1) le_rfl hq'
    have hqA : q ∈ c.activeAfter m := hstay.1
    obtain ⟨hrec, hdm, _⟩ := UpdateRecords.activeAfter_record hqA
    have hbpos := A.bRad_pos_of q.date
    obtain ⟨y, r, hball⟩ := UpdateRecords.IsRecord.exists_leastBall hrec hbpos
    have hbr := UpdateRecords.IsRecord.bRad_le_radius
      (lt_of_lt_of_le (by norm_num) A.dim) hrec hbpos hball
    let e : PendingEntry d := ⟨PendingKind.cont, q, y,
      (2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - q.date)) * r⟩
    have hec : e ∈ (c.st (m + 1)).pending := by
      rw [A.run m le_rfl]
      exact Or.inl ⟨q, hstay, y, r, hball, rfl⟩
    have hbase : p₀ ∈ eBall e.baseCenter e.baseRadius := by
      have h1 : PDE.vecEuclideanNorm (p₀ - y) ≤ r := hball.1 hp
      have hdm' : (q.date : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hdm.trans m.le_succ
      have hfac : 2 * r ≤ (2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - q.date)) * r :=
        mul_le_mul_of_nonneg_right (by linarith only [hdm']) (by linarith only [hbr, hbpos])
      change PDE.vecEuclideanNorm (p₀ - y) < _
      change _ < (2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - q.date)) * r
      linarith only [h1, hfac, hbr, hbpos]
    have he' : e ∈ (c'.st (m + 1)).pending :=
      (A.pending (m + 1) le_rfl e ⟨p₀, hbase, hnear.mono (by linarith only [hs, hu])⟩).mp hec
    rw [A.run' m le_rfl] at he'
    rcases he' with ⟨q', hq', y', r', _, heq⟩ | ⟨_, _, _, _, q', _, heq⟩
    · have hqq : q = q' := congrArg PendingEntry.owner heq
      exact UpdateRecords.stays_subset_activeAfter (hqq ▸ hq')
    · exact (PendingKind.noConfusion (congrArg PendingEntry.kind heq))


end MaskAgree

end IsotropicDrift.Construction

end
