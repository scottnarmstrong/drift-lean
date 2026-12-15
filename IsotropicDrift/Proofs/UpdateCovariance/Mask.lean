/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Proofs.UpdateCovariance.Geometry
import IsotropicDrift.Proofs.UpdateRecords.Records

/-!
# The mask `𝒫_n^-` under a motion (Section 11, Section 13)

"The records active after output `n` are those of date `n` and the owners of the continuing
entries of `𝒫_n`." Hence the mask is determined by the data of date `n` alone — the good events,
the holes, the scalar field and the pending family of the stage-`n` state — and it commutes with
the motion as soon as these do. No covariance of an earlier update is used.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

variable {d : ℕ}

/-- **The records active after output `n`** are those of date `n` and the owners of the continuing
entries of the pending family of stage `n` (Section 11). -/
theorem updCov_activeAfter_eq (c : RepairCtx d) (n : ℕ)
    (hpend : (n = 0 ∧ (c.st n).pending = ∅) ∨
      ∃ m, n = m + 1 ∧ (c.st n).pending = c.pendingNext m)
    (hb : ∀ h, 0 < c.bRad h) :
    c.activeAfter n = c.recordsOfDate n ∪
      {q | ∃ e ∈ (c.st n).pending, e.kind = PendingKind.cont ∧ e.owner = q} := by
  rcases hpend with ⟨rfl, hP⟩ | ⟨m, rfl, hP⟩
  · have h : {q | ∃ e ∈ (c.st 0).pending, e.kind = PendingKind.cont ∧ e.owner = q} = ∅ := by
      refine eq_empty_of_forall_notMem fun q => ?_
      rintro ⟨e, he, -⟩
      rw [hP] at he
      exact he
    rw [h, union_empty]
    rfl
  · have h : {q | ∃ e ∈ (c.st (m + 1)).pending, e.kind = PendingKind.cont ∧ e.owner = q} =
        c.stays m := by
      ext q
      rw [hP]
      constructor
      · rintro ⟨e, he | he, hk, rfl⟩
        · obtain ⟨q', hq', y, r, -, rfl⟩ := he
          exact hq'
        · obtain ⟨-, α, -, -, q', -, rfl⟩ := he
          cases hk
      · intro hq
        have hact : q ∈ c.activeAfter m := hq.1
        have hrec := (UpdateRecords.activeAfter_record hact).1
        obtain ⟨y, r, hyr⟩ := UpdateRecords.IsRecord.exists_leastBall hrec (hb q.date)
        exact ⟨_, Or.inl ⟨q, hq, y, r, hyr, rfl⟩, rfl, rfl⟩
    rw [h]
    rfl

namespace UpdCovMotion

variable (g : UpdCovMotion d)

/-- The pending entry moved by the motion. -/
noncomputable def pentry (e : PendingEntry d) : PendingEntry d := PendingEntry.mapCenters g.T e

open scoped Classical in
/-- The record moved by the motion: the same date, the sites moved. -/
noncomputable def record (q : Record d) : Record d := ⟨q.date, q.sites.image g.T⟩

theorem record_date (q : Record d) : (g.record q).date = q.date := by
  unfold record
  rfl

theorem coe_record_sites (q : Record d) :
    ((g.record q).sites : Set (Vec d)) = g.T '' (q.sites : Set (Vec d)) := by
  classical
  unfold record
  exact Finset.coe_image

theorem record_surjective : Function.Surjective (g.record) := by
  classical
  intro q
  refine ⟨⟨q.date, q.sites.image g.T.symm⟩, ?_⟩
  cases q with
  | mk date sites =>
    unfold record
    simp only [Record.mk.injEq, true_and, Finset.image_image]
    refine (Finset.image_congr fun x _ => ?_).trans Finset.image_id
    exact g.T.apply_symm_apply x

theorem pentry_eq_mapCenters (e : PendingEntry d) :
    g.pentry e = PendingEntry.mapCenters g.T e := by
  unfold pentry
  rfl

theorem pentry_kind (e : PendingEntry d) : (g.pentry e).kind = e.kind := by
  unfold pentry PendingEntry.mapCenters
  rfl

theorem pentry_owner (e : PendingEntry d) : (g.pentry e).owner = g.record e.owner := by
  classical
  unfold pentry PendingEntry.mapCenters record
  convert rfl

theorem pentry_baseCenter (e : PendingEntry d) : (g.pentry e).baseCenter = g.T e.baseCenter := by
  unfold pentry PendingEntry.mapCenters
  rfl

theorem pentry_baseRadius (e : PendingEntry d) : (g.pentry e).baseRadius = e.baseRadius := by
  unfold pentry PendingEntry.mapCenters
  rfl

theorem region_move (D : Set (Hole d)) (B : Set (Vec d)) :
    region (g.hole '' D) (g.T '' B) = g.T '' region D B := by
  have hD (H : Hole d) :
      (eBall (g.hole H).rootCenter (1.85 * (g.hole H).rootRadius) ∩ g.T '' B).Nonempty ↔
        (eBall H.rootCenter (1.85 * H.rootRadius) ∩ B).Nonempty := by
    rw [g.hole_rootCenter, g.hole_rootRadius, ← g.image_eBall, ← image_inter g.T.injective,
      image_nonempty]
  unfold region
  simp only [image_union, image_iUnion, biUnion_image]
  refine congrArg _ (iUnion₂_congr fun H _ => ?_)
  exact iUnion_congr_Prop (hD H) fun _ => g.hole_carrier H

theorem pendingMaterial_move (D : Set (Hole d)) (P : Set (PendingEntry d)) :
    pendingMaterial (g.hole '' D) (g.pentry '' P) = g.T '' pendingMaterial D P := by
  unfold pendingMaterial
  simp only [image_iUnion, biUnion_image]
  refine iUnion₂_congr fun e _ => ?_
  rw [g.pentry_baseCenter, g.pentry_baseRadius, ← g.image_eBall, g.region_move]

theorem isMinEnclosingBall_move (E : Set (Vec d)) (y : Vec d) (r : ℝ) :
    IsMinEnclosingBall (g.T '' E) (g.T y, r) ↔ IsMinEnclosingBall E (y, r) := by
  have h (z : Vec d) (t : ℝ) : g.T '' E ⊆ closedEBall (g.T z) t ↔ E ⊆ closedEBall z t := by
    rw [image_subset_iff]
    refine forall₂_congr fun x _ => ?_
    change vecEuclideanNorm (g.T x - g.T z) ≤ t ↔ vecEuclideanNorm (x - z) ≤ t
    rw [g.norm_T_sub]
  unfold IsMinEnclosingBall
  refine and_congr (h y r) ?_
  constructor
  · intro H c t hc
    exact H (g.T c) t ((h c t).mpr hc)
  · intro H c t hc
    obtain ⟨c, rfl⟩ := g.T.surjective c
    exact H c t ((h c t).mp hc)

/-- The data of date `n` of two repair histories are related by the motion. -/
structure MovedDate (n : ℕ) (c c' : RepairCtx d) : Prop where
  p : c'.p = c.p
  good : ∀ w, c'.good n (g.lat w) ↔ c.good n w
  labels : (c'.st n).labels = g.lab '' (c.st n).labels
  pending : (c'.st n).pending = g.pentry '' (c.st n).pending
  rho : ∀ y, (c'.st n).fields.rho (g.T y) = (c.st n).fields.rho y
  generation : ∀ β ∈ (c.st n).labels, β.generation ≤ n

variable {n : ℕ} {c c' : RepairCtx d} (M : g.MovedDate n c c')

include M

theorem holes_date : c'.holes n = g.hole '' c.holes n := by
  change holes c.p (c'.st n).labels = g.hole '' holes c.p (c.st n).labels
  rw [M.labels, g.holes_lab c.p M.generation]

omit M in
private theorem bRad_date (M : g.MovedDate n c c') (h : ℕ) : c'.bRad h = c.bRad h :=
  congrArg (fun q : ConstructionParams d => 66 * Real.sqrt d * q.S.r h) M.p

theorem failureSites_date : c'.failureSites n = g.T '' c.failureSites n := by
  ext x
  obtain ⟨x, rfl⟩ := g.T.surjective x
  rw [g.mem_image_T]
  refine or_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨w', hw', hg⟩
    obtain ⟨w, rfl⟩ := g.lat.surjective w'
    rw [g.latticePoint_lat] at hw'
    exact ⟨w, g.T.injective hw', fun h => hg ((M.good w).mpr h)⟩
  · rintro ⟨w, rfl, hg⟩
    exact ⟨g.lat w, (g.latticePoint_lat w).symm, fun h => hg ((M.good w).mp h)⟩
  · rw [g.holes_date M, M.pending, g.pendingMaterial_move, M.p, exists_mem_image]
    refine exists_congr fun D => and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
    · exact g.T.injective.eq_iff
    · exact disjoint_image_iff g.T.injective
    · rw [g.hole_carrier, exists_mem_image]
      simp only [M.rho]

private theorem clusterSet_date (h : ℕ) (S : Set (Vec d)) :
    c'.clusterSet h (g.T '' S) = g.T '' c.clusterSet h S := by
  unfold RepairCtx.clusterSet
  simp only [biUnion_image, image_iUnion, g.bRad_date M, g.image_eBall]

private theorem isRawSites_date (S : Set (Vec d)) :
    c'.IsRawSites n (g.T '' S) ↔ c.IsRawSites n S := by
  have hF := g.failureSites_date M
  let R : Vec d → Vec d → Prop := fun a a' => a ∈ c.failureSites n ∧ a' ∈ c.failureSites n ∧
    vecEuclideanNorm (a - a') < 2 * c.bRad n
  let R' : Vec d → Vec d → Prop := fun a a' => a ∈ c'.failureSites n ∧
    a' ∈ c'.failureSites n ∧ vecEuclideanNorm (a - a') < 2 * c'.bRad n
  have hedge (a b : Vec d) : R' (g.T a) (g.T b) ↔ R a b := by
    simp only [R, R', hF, g.mem_image_T, g.norm_T_sub, g.bRad_date M]
  have hreach (a b : Vec d) :
      Relation.ReflTransGen R' (g.T a) (g.T b) ↔ Relation.ReflTransGen R a b := by
    constructor
    · intro hr
      have h := Relation.ReflTransGen.lift (p := R) g.T.symm (fun u v huv => by
        obtain ⟨u, rfl⟩ := g.T.surjective u
        obtain ⟨v, rfl⟩ := g.T.surjective v
        change R (g.T.symm (g.T u)) (g.T.symm (g.T v))
        rw [g.T.symm_apply_apply, g.T.symm_apply_apply]
        exact (hedge u v).mp huv) _ _ hr
      change Relation.ReflTransGen R (g.T.symm (g.T a)) (g.T.symm (g.T b)) at h
      rwa [g.T.symm_apply_apply, g.T.symm_apply_apply] at h
    · intro hr
      exact Relation.ReflTransGen.lift g.T (fun u v huv => (hedge u v).mpr huv) _ _ hr
  have hset (x₀ : Vec d) : (g.T '' S = {x | Relation.ReflTransGen R' (g.T x₀) x}) ↔
      S = {x | Relation.ReflTransGen R x₀ x} := by
    have himage : {x | Relation.ReflTransGen R' (g.T x₀) x} =
        g.T '' {x | Relation.ReflTransGen R x₀ x} := by
      ext x
      obtain ⟨x, rfl⟩ := g.T.surjective x
      rw [g.mem_image_T]
      exact hreach x₀ x
    rw [himage]
    exact g.T.injective.image_injective.eq_iff
  change (∃ x₀ ∈ c'.failureSites n, g.T '' S = {x | Relation.ReflTransGen R' x₀ x}) ↔
    ∃ x₀ ∈ c.failureSites n, S = {x | Relation.ReflTransGen R x₀ x}
  rw [hF, exists_mem_image]
  exact exists_congr fun x₀ => and_congr_right fun _ => hset x₀

theorem cluster_date (q : Record d) : c'.cluster (g.record q) = g.T '' c.cluster q := by
  unfold RepairCtx.cluster
  rw [g.coe_record_sites, g.record_date]
  exact g.clusterSet_date M _ _

theorem recordsOfDate_date : c'.recordsOfDate n = g.record '' c.recordsOfDate n := by
  have h (q : Record d) (hq : q.date = n) : c'.IsRecord (g.record q) ↔ c.IsRecord q := by
    unfold RepairCtx.IsRecord
    refine and_congr ?_ ?_
    · rw [g.coe_record_sites, g.record_date, hq]
      exact g.isRawSites_date M _
    · rw [g.cluster_date M, g.record_date]
      have ha : c'.aRad q.date = c.aRad q.date :=
        congrArg (fun r : ConstructionParams d =>
          262 * Real.sqrt d * (r.S.capN (q.date + 8) : ℝ) * r.S.r q.date) M.p
      simp only [forall_mem_image, g.norm_T_sub, ha]
  ext q
  obtain ⟨q, rfl⟩ := g.record_surjective q
  constructor
  · rintro ⟨hq, hr⟩
    rw [g.record_date] at hq
    exact mem_image_of_mem _ ⟨hq, (h q hq).mp hr⟩
  · rintro ⟨q', ⟨hq, hr⟩, e⟩
    rw [← e]
    exact ⟨(g.record_date q').trans hq, (h q' hq).mpr hr⟩

theorem isBase_date (q : Record d) (t : ℕ) (B : Set (Vec d)) :
    c'.IsBase (g.record q) t (g.T '' B) ↔ c.IsBase q t B := by
  have hleast (y : Vec d) (r : ℝ) :
      c'.IsLeastBallOf (g.record q) (g.T y) r ↔ c.IsLeastBallOf q y r := by
    unfold RepairCtx.IsLeastBallOf
    rw [g.cluster_date M]
    exact g.isMinEnclosingBall_move _ _ _
  have hbase (y : Vec d) (r : ℝ) :
      recordBase (g.record q) t (g.T y) r = g.T '' recordBase q t y r := by
    unfold recordBase
    rw [g.record_date, g.image_eBall]
  constructor
  · rintro ⟨y, r, hy, hB⟩
    obtain ⟨y, rfl⟩ := g.T.surjective y
    rw [hbase] at hB
    exact ⟨y, r, (hleast y r).mp hy, g.T.injective.image_injective hB⟩
  · rintro ⟨y, r, hy, rfl⟩
    exact ⟨g.T y, r, (hleast y r).mpr hy, (hbase y r).symm⟩

/-- **The mask commutes with the motion** (Section 11, Section 13). -/
theorem mask_move
    (hpend : (n = 0 ∧ (c.st n).pending = ∅) ∨
      ∃ m, n = m + 1 ∧ (c.st n).pending = c.pendingNext m)
    (hpend' : (n = 0 ∧ (c'.st n).pending = ∅) ∨
      ∃ m, n = m + 1 ∧ (c'.st n).pending = c'.pendingNext m)
    (hb : ∀ h, 0 < c.bRad h) : c'.mask n = g.T '' c.mask n := by
  have hb' (h : ℕ) : 0 < c'.bRad h := by
    rw [g.bRad_date M]
    exact hb h
  have hact : c'.activeAfter n = g.record '' c.activeAfter n := by
    rw [updCov_activeAfter_eq c' n hpend' hb', updCov_activeAfter_eq c n hpend hb, image_union,
      g.recordsOfDate_date M]
    refine congrArg _ ?_
    ext q
    constructor
    · rintro ⟨e, he, hk, rfl⟩
      rw [M.pending] at he
      obtain ⟨e, he, rfl⟩ := he
      rw [g.pentry_kind] at hk
      exact ⟨e.owner, ⟨e, he, hk, rfl⟩, (g.pentry_owner e).symm⟩
    · rintro ⟨_, ⟨e, he, hk, rfl⟩, rfl⟩
      refine ⟨g.pentry e, ?_, ?_, g.pentry_owner e⟩
      · rw [M.pending]
        exact mem_image_of_mem _ he
      · rwa [g.pentry_kind]
  have hregion (B : Set (Vec d)) : c'.regionAt n (g.T '' B) = g.T '' c.regionAt n B := by
    unfold RepairCtx.regionAt
    rw [g.holes_date M, g.region_move]
  ext x
  obtain ⟨x, rfl⟩ := g.T.surjective x
  rw [g.mem_image_T]
  constructor
  · rintro ⟨q, hq, B, hB, hx⟩
    rw [hact] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨B, rfl⟩ := g.T.surjective.image_surjective B
    rw [hregion, g.mem_image_T] at hx
    exact ⟨q, hq, B, (g.isBase_date M q _ B).mp hB, hx⟩
  · rintro ⟨q, hq, B, hB, hx⟩
    refine ⟨g.record q, ?_, g.T '' B, (g.isBase_date M q _ B).mpr hB, ?_⟩
    · rw [hact]
      exact mem_image_of_mem _ hq
    · rw [hregion]
      exact mem_image_of_mem _ hx

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
