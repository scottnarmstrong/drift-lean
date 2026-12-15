/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsLocal.LocalGeometry
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# Failure sites, records and active records near a set (Section 13)

Following the failure sites along overlapping balls, the raw clusters near `U` which are records
are the same for two histories agreeing near `U`; the records active after output `n` are those
of date `n` and the owners of the continuing records of `𝒫_n`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace RecordsAgree

variable {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n h : ℕ} (A : RecordsAgree c c' U n)

include A

theorem radius_eq (k : ℕ) : c'.p.S.r k = c.p.S.r k :=
  congrArg (fun q : ConstructionParams d => q.S.r k) A.p

theorem recBRad_eq (k : ℕ) : c'.bRad k = c.bRad k :=
  congrArg (fun q : ConstructionParams d => 66 * Real.sqrt d * q.S.r k) A.p

theorem recARad_eq (k : ℕ) : c'.aRad k = c.aRad k :=
  congrArg (fun q : ConstructionParams d =>
    262 * Real.sqrt d * (q.S.capN (k + 8) : ℝ) * q.S.r k) A.p

theorem recCluster_eq (q : Record d) : c'.cluster q = c.cluster q := by
  unfold RepairCtx.cluster RepairCtx.clusterSet
  rw [A.recBRad_eq]

theorem recIsLeastBallOf_iff (q : Record d) (y : PDE.Vec d) (r : ℝ) :
    c'.IsLeastBallOf q y r ↔ c.IsLeastBallOf q y r := by
  unfold RepairCtx.IsLeastBallOf
  rw [A.recCluster_eq]

theorem recIsBase_iff (q : Record d) (t : ℕ) (B : Set (PDE.Vec d)) :
    c'.IsBase q t B ↔ c.IsBase q t B := by
  simp only [RepairCtx.IsBase, A.recIsLeastBallOf_iff]

theorem bRad_pos_of (k : ℕ) : 0 < c.bRad k :=
  UpdateRecords.bRad_pos c (lt_of_lt_of_le (by norm_num) A.dim) k
    (hierarchy_radius_pos c.p.S k)

theorem aRad_le (hh : h ≤ n) : c.aRad h ≤ c.p.S.r (n + 1) / 7 :=
  (A.scales.cluster_radii c rfl hh).1

theorem bRad_le (hh : h ≤ n) : c.bRad h ≤ c.p.S.r (n + 1) / 30 :=
  (A.scales.cluster_radii c rfl hh).2

/-- A failure site of date `h ≤ n` within `2.8T` of `U` is one for both histories. -/
theorem failure_mem (hh : h ≤ n) {x : PDE.Vec d} (hx : x ∈ c.failureSites h)
    (hnear : RecNear U (2.8 * c.p.S.r (n + 1)) x) : x ∈ c'.failureSites h := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hr := hierarchy_radius_pos c.p.S h
  have hsmall := A.small_r hh
  rcases hx with ⟨w, rfl, hg⟩ | ⟨D, hD, rfl, hdis, y, hy, hρ⟩
  · refine Or.inl ⟨w, rfl, fun hg' => hg ?_⟩
    exact (A.good h hh w (hnear.mono (by linarith only [hT]))).mpr hg'
  have hD' : D ∈ c'.holes h := A.hole_mem hh hD (hnear.mono (by linarith only [hT]))
  have hF := (A.scales.facts.holeFacts h (c.st h) (A.adm h hh)).hole D hD
  have hF' := A.scales'.facts.holeFacts h (c'.st h) (A.symm.adm h hh)
  obtain ⟨_, _, hsub, _, hrad, _⟩ := hF
  have hnearD (v : PDE.Vec d)
      (hv : PDE.vecEuclideanNorm (v - D.rootCenter) < 1.85 * D.rootRadius) :
      RecNear U (3 * c.p.S.r (n + 1)) v := by
    have h0 := PDE.vecEuclideanNorm_nonneg (v - D.rootCenter)
    exact hnear.step (ρ := c.p.S.r h) (by linarith only [hv, hrad, hr, h0])
      (by linarith only [hsmall, hT, hr])
  have h185 (v : PDE.Vec d) (hv : v ∈ D.carrier) :
      PDE.vecEuclideanNorm (v - D.rootCenter) < 1.85 * D.rootRadius := by
    have h0 : PDE.vecEuclideanNorm (v - D.rootCenter) < 1.01 * D.rootRadius := hsub hv
    have h1 := PDE.vecEuclideanNorm_nonneg (v - D.rootCenter)
    linarith only [h0, h1]
  refine Or.inr ⟨D, hD', rfl, ?_, y, hy, ?_⟩
  · refine disjoint_left.mpr fun z hzD hz => ?_
    obtain ⟨e, he, hzr⟩ := mem_iUnion₂.mp hz
    have hmat (hmem : e ∈ (c.st h).pending)
        (hzc : z ∈ region (c.holes h) (eBall e.baseCenter e.baseRadius)) : False :=
      disjoint_left.mp hdis hzD (mem_iUnion₂.mpr ⟨e, hmem, hzc⟩)
    have hback (v : PDE.Vec d) (hv : v ∈ eBall e.baseCenter e.baseRadius)
        (hvD : PDE.vecEuclideanNorm (v - D.rootCenter) < 1.85 * D.rootRadius) :
        e ∈ (c.st h).pending := (A.pending h hh e ⟨v, hv, hnearD v hvD⟩).mpr he
    rcases hzr with hzB | hzH
    · exact hmat (hback z hzB (h185 z hzD)) (Or.inl hzB)
    obtain ⟨H, hH, hzH⟩ := mem_iUnion₂.mp hzH
    obtain ⟨⟨v, hvH, hvB⟩, hzH⟩ := mem_iUnion.mp hzH
    have heq : H = D := hF'.disjoint H hH D hD' ⟨z, hzH, hzD⟩
    subst heq
    refine hmat (hback v hvB hvH) (Or.inr ?_)
    exact mem_iUnion₂.mpr ⟨H, hD, mem_iUnion.mpr ⟨⟨v, hvH, hvB⟩, hzD⟩⟩
  · rw [← A.rho h hh y (hnearD y (h185 y hy)), A.radius_eq,
      show c'.p.K.delta1 c'.p.α = c.p.K.delta1 c.p.α from
        congrArg (fun q : ConstructionParams d => q.K.delta1 q.α) A.p]
    exact hρ

/-- A record of date `h ≤ n` whose raw cluster comes within `2.5T` of `U` is a record of both
histories. -/
theorem isRecord_transfer {q : Record d} (hq : q.date ≤ n) (hrec : c.IsRecord q) {s : ℝ}
    {p₀ : PDE.Vec d} (hp : p₀ ∈ c.cluster q) (hnear : RecNear U s p₀)
    (hs : s ≤ 2.5 * c.p.S.r (n + 1)) : c'.IsRecord q := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hA := A.aRad_le hq
  have hB := A.bRad_le hq
  have hbpos := A.bRad_pos_of q.date
  have hsite (x : PDE.Vec d) (hx : x ∈ (q.sites : Set (PDE.Vec d))) :
      RecNear U (s + c.aRad q.date) x := by
    have hxc : x ∈ c.cluster q := UpdateRecords.eBall_subset_clusterSet hx
      (UpdateRecords.mem_eBall_self hbpos)
    exact hnear.step (hrec.2 x hxc p₀ hp) le_rfl
  have hsite' (x : PDE.Vec d) (hx : x ∈ (q.sites : Set (PDE.Vec d))) :
      RecNear U (2.8 * c.p.S.r (n + 1)) x :=
    (hsite x hx).mono (by linarith only [hs, hA, hT])
  have hnext (a b : PDE.Vec d) (ha : a ∈ (q.sites : Set (PDE.Vec d)))
      (hab : PDE.vecEuclideanNorm (a - b) < 2 * c.bRad q.date) :
      RecNear U (2.8 * c.p.S.r (n + 1)) b := by
    refine (hsite a ha).step (ρ := 2 * c.bRad q.date) ?_ (by linarith only [hs, hA, hB, hT])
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
  have hx₀' : x₀ ∈ c'.failureSites q.date := A.failure_mem hq hx₀ (hsite' x₀ hx₀S)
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
      refine ih.tail ⟨A.failure_mem hq step.1 (hsite' a haS),
        A.failure_mem hq step.2.1 (hsite' b hbS), ?_⟩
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
        refine A.symm.failure_mem hq step.2.1 ?_
        rw [A.radius_eq]
        exact hnext a b ih hab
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
    {s : ℝ} {p₀ : PDE.Vec d} (hp : p₀ ∈ c.cluster q) (hnear : RecNear U s p₀)
    (hs : s ≤ 2.5 * c.p.S.r (n + 1)) : q ∈ c'.recordsOfDate h :=
  ⟨hq.1, A.isRecord_transfer (hq.1.le.trans hh) hq.2 hp hnear hs⟩

/-- A record active after output `n` whose raw cluster comes within `2.5T` of `U` is active
after output `n` in both histories. -/
theorem active_transfer {q : Record d} (hq : q ∈ c.activeAfter n) {s : ℝ} {p₀ : PDE.Vec d}
    (hp : p₀ ∈ c.cluster q) (hnear : RecNear U s p₀) (hs : s ≤ 2.5 * c.p.S.r (n + 1)) :
    q ∈ c'.activeAfter n := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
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
      (A.pending (m + 1) le_rfl e ⟨p₀, hbase, hnear.mono (by linarith only [hs, hT])⟩).mp hec
    rw [A.run' m le_rfl] at he'
    rcases he' with ⟨q', hq', y', r', _, heq⟩ | ⟨_, _, _, _, q', _, heq⟩
    · have hqq : q = q' := congrArg PendingEntry.owner heq
      exact UpdateRecords.stays_subset_activeAfter (hqq ▸ hq')
    · exact (PendingKind.noConfusion (congrArg PendingEntry.kind heq))

end RecordsAgree

end IsotropicDrift.Construction

end
