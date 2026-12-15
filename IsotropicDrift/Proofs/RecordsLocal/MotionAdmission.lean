/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsLocal.Motion
public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RecordsLocal.MotionMerges
import IsotropicDrift.Proofs.Fill.QuotientCovariance
import IsotropicDrift.Proofs.FixedObstacle.Covariance

/-!
# Admission, labels and pending family of two histories related by a motion (Section 13)

The cutoffs, the tests (T1)–(T3), the active records, the new labels and the pending family of
the step move by the motion.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace RecordsMotion

variable {n k : ℕ} {c c' : RepairCtx d} {e : PDE.Vec d ≃ₜ PDE.Vec d}
  (M : RecordsMotion n c c' e)

include M

theorem distN_eq (hk : k ≤ n) (x y : PDE.Vec d) :
    distN c'.p (c'.st k).labels (e x) (e y) = distN c.p (c.st k).labels x y := by
  have hcr : (fun β : Label d => (β.center, 4 * cRad d * β.radius)) '' (c'.st k).labels =
      (fun b : PDE.Vec d × ℝ => (e b.1, b.2)) ''
        ((fun β : Label d => (β.center, 4 * cRad d * β.radius)) '' (c.st k).labels) := by
    rw [M.labels k hk, image_image, image_image]
    rfl
  change quotientDistBalls
      ((fun β : Label d => (β.center, 4 * cRad d * β.radius)) '' (c'.st k).labels) (e x) (e y) = _
  rw [hcr, fill_quotientDistBalls_map e M.norm]
  rfl

theorem phi_eq (hk : k ≤ n) (α : CandBall d) (x : PDE.Vec d) :
    c'.phi k (motionCand e α) (e x) = c.phi k α x := by
  unfold RepairCtx.phi
  rw [show (motionCand e α).center = e α.center from rfl,
    show (motionCand e α).radius = α.radius from rfl, M.distN_eq hk]

theorem theta_eq (hk : k ≤ n) (γ : GroupBall d) (x : PDE.Vec d) :
    c'.theta k (motionGroup e γ) (e x) = c.theta k γ x := by
  unfold RepairCtx.theta
  refine congrArg (1 - ·) ?_
  change (∏ᶠ α ∈ motionCand e '' γ.ancestry, (1 - c'.phi k α (e x))) = _
  rw [finprod_mem_image (motionCand e).injective.injOn]
  exact finprod_mem_congr rfl fun α _ => by rw [M.phi_eq hk]

theorem coreExterior_eq (γ : GroupBall d) :
    coreExterior (motionGroup e γ) = e '' coreExterior γ := by
  have h₁ : repairBall (motionGroup e γ) = e '' repairBall γ := (M.image_eBall _ _).symm
  have h₂ : (⋃ co ∈ groupCores (motionGroup e γ), closedEBall co.center co.radius) =
      e '' ⋃ co ∈ groupCores γ, closedEBall co.center co.radius := by
    rw [groupCores_eq, biUnion_image, image_iUnion₂]
    exact iUnion₂_congr fun co _ => (motion_image_closedEBall M.norm _ _).symm
  unfold coreExterior
  rw [h₁, h₂, image_sdiff e.injective]

theorem oldObstacle_eq (hk : k ≤ n) :
    oldObstacle c'.p (c'.st k).labels = e '' oldObstacle c.p (c.st k).labels := by
  have hnom : nominalList (c'.st k).labels = mapBall e '' nominalList (c.st k).labels := by
    rw [M.labels k hk, nominalList, nominalList, image_image, image_image]
    rfl
  have hgen : ∀ B ∈ nominalList (c.st k).labels, B.label.generation ≤ k := by
    rintro _ ⟨β, hβ, rfl⟩
    exact M.generation k hk β hβ
  change ballsUnion (obstacleBalls 2.50 (nominalList (c'.st k).labels)) =
    e '' ballsUnion (obstacleBalls 2.50 (nominalList (c.st k).labels))
  rw [hnom, obstacleBalls_map_homeomorph e M.norm 2.50 _ k hgen]
  ext y
  simp only [ballsUnion, image_iUnion, biUnion_image]
  refine Iff.of_eq (congrArg (y ∈ ·) (iUnion₂_congr fun B _ => ?_))
  exact (M.image_eBall B.center B.radius).symm

theorem t1_iff (hk : k ≤ n) (γ : GroupBall d) :
    c'.T1 k (motionGroup e γ) ↔ c.T1 k γ := by
  unfold RepairCtx.T1
  refine forall_congr' fun h => imp_congr_right fun _ => imp_congr_right fun h5 => ?_
  have hh : h ≤ n := by omega
  have hset : {q ∈ c'.recordsOfDate h | (c'.cluster q ∩
        cube (motionGroup e γ).center (3 * c'.p.S.r (k + 1))).Nonempty} =
      motionRecord e '' {q ∈ c.recordsOfDate h |
        (c.cluster q ∩ cube γ.center (3 * c.p.S.r (k + 1))).Nonempty} := by
    have hr : c'.p.S.r (k + 1) = c.p.S.r (k + 1) :=
      congrArg (fun q : ConstructionParams d => q.S.r (k + 1)) M.p
    ext q
    obtain ⟨q, rfl⟩ := (motionRecord e).surjective q
    rw [(motionRecord e).injective.mem_set_image]
    refine and_congr ?_ ?_
    · rw [M.recordsOfDate_eq hh]
      exact (motionRecord e).injective.mem_set_image
    · rw [M.cluster_eq, show (motionGroup e γ).center = e γ.center from rfl, hr, ← M.image_cube,
        ← image_inter e.injective, image_nonempty]
  have hc : c'.p.S.capN (h + 8) = c.p.S.capN (h + 8) :=
    congrArg (fun q : ConstructionParams d => q.S.capN (h + 8)) M.p
  rw [hset, (motionRecord e).injective.encard_image, hc]

theorem theta_residual_ae (hk : k ≤ n) (γ : GroupBall d) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      PDE.vecEuclideanNorm (c'.theta k (motionGroup e γ) (e x) • c'.eNew k (e x)) =
        PDE.vecEuclideanNorm (c.theta k γ x • c.eNew k x) := by
  filter_upwards [M.residual k hk] with x hx
  rw [M.theta_eq hk, PDE.vecEuclideanNorm_smul, PDE.vecEuclideanNorm_smul, hx]

theorem t2_iff (hk : k ≤ n) (γ : GroupBall d) :
    c'.T2 k (motionGroup e γ) ↔ c.T2 k γ := by
  have hm := (M.preserving.restrict_image_emb e.measurableEmbedding (coreExterior γ)).map_eq
  have h : eLpNorm (fun x => PDE.vecEuclideanNorm
        (c'.theta k (motionGroup e γ) x • c'.eNew k x)) (2 * d : ℕ)
        (volume.restrict (coreExterior (motionGroup e γ))) =
      eLpNorm (fun x => PDE.vecEuclideanNorm (c.theta k γ x • c.eNew k x)) (2 * d : ℕ)
        (volume.restrict (coreExterior γ)) := by
    rw [M.coreExterior_eq, ← hm, e.measurableEmbedding.eLpNorm_map_measure]
    exact eLpNorm_congr_ae (ae_restrict_of_ae (M.theta_residual_ae hk γ))
  have hr : ENNReal.ofReal (c'.p.S.r (k + 1) ^ (1 / 2 : ℝ)) =
      ENNReal.ofReal (c.p.S.r (k + 1) ^ (1 / 2 : ℝ)) :=
    congrArg (fun q : ConstructionParams d => ENNReal.ofReal (q.S.r (k + 1) ^ (1 / 2 : ℝ))) M.p
  have hb : ENNReal.ofReal (2 * c'.p.S.eps (k + 1) * c'.p.S.bigL (k + 1) ^ (-(5 / 4 : ℝ))) =
      ENNReal.ofReal (2 * c.p.S.eps (k + 1) * c.p.S.bigL (k + 1) ^ (-(5 / 4 : ℝ))) :=
    congrArg (fun q : ConstructionParams d =>
      ENNReal.ofReal (2 * q.S.eps (k + 1) * q.S.bigL (k + 1) ^ (-(5 / 4 : ℝ)))) M.p
  unfold RepairCtx.T2
  rw [h, hr, hb]

theorem t3_iff (hk : k ≤ n) (γ : GroupBall d) :
    c'.T3 k (motionGroup e γ) ↔ c.T3 k γ := by
  unfold RepairCtx.T3
  refine and_congr ?_ ?_
  · have hm := (M.preserving.restrict_image_emb e.measurableEmbedding
      (coreExterior γ ∩ oldObstacle c.p (c.st k).labels)).map_eq
    rw [M.coreExterior_eq, M.oldObstacle_eq hk, ← image_inter e.injective, ← hm,
      e.measurableEmbedding.ae_map_iff]
    refine Filter.eventually_congr (ae_restrict_of_ae ?_)
    filter_upwards [M.theta_residual_ae hk γ] with x hx
    rw [← PDE.vecEuclideanNorm_eq_zero_iff, ← PDE.vecEuclideanNorm_eq_zero_iff, hx]
  · have hc : min (gammaStar c'.p.S) (c'.p.S.r (k + 1 - 9) ^ (-(0.25 * c'.p.K.tau c'.p.α))) =
        min (gammaStar c.p.S) (c.p.S.r (k + 1 - 9) ^ (-(0.25 * c.p.K.tau c.p.α))) :=
      congrArg (fun q : ConstructionParams d =>
        min (gammaStar q.S) (q.S.r (k + 1 - 9) ^ (-(0.25 * q.K.tau q.α)))) M.p
    rw [groupCores_eq, forall_mem_image]
    refine forall₂_congr fun co _ => ?_
    have hann : closedEBall (motionCore e co).center (4 * (motionCore e co).radius) \
          eBall (motionCore e co).center (2 * (motionCore e co).radius) =
        e '' (closedEBall co.center (4 * co.radius) \ eBall co.center (2 * co.radius)) := by
      rw [image_sdiff e.injective, motion_image_closedEBall M.norm, M.image_eBall]
      rfl
    rw [M.oldObstacle_eq hk, hann, ← image_inter e.injective, forall_mem_image, hc]
    refine forall₂_congr fun x hx => ?_
    rw [← e.image_connectedComponentIn hx.1]
    simp only [forall_mem_image, M.norm]
    rfl

theorem admittedWith_eq (hk : k ≤ n) (A : Set (Record d)) :
    c'.admittedWith (motionRecord e '' A) k = motionGroup e '' c.admittedWith A k := by
  ext γ
  obtain ⟨γ, rfl⟩ := (motionGroup e).surjective γ
  rw [(motionGroup e).injective.mem_set_image]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr (M.t1_iff hk γ)
    (and_congr (M.t2_iff hk γ) (M.t3_iff hk γ))))
  rw [M.groups_eq hk]
  exact (motionGroup e).injective.mem_set_image

omit M in
private theorem staysFrom_image (A : Set (Record d)) (k : ℕ) (adm : Set (GroupBall d)) :
    staysFrom (motionRecord e '' A) k (motionGroup e '' adm) =
      motionRecord e '' staysFrom A k adm := by
  ext q
  obtain ⟨q, rfl⟩ := (motionRecord e).surjective q
  rw [(motionRecord e).injective.mem_set_image]
  refine and_congr (motionRecord e).injective.mem_set_image (and_congr Iff.rfl ?_)
  rw [forall_mem_image]
  refine forall₂_congr fun γ _ => ?_
  rw [groupRecords_eq]
  exact not_congr (motionRecord e).injective.mem_set_image

/-- The active records move by the motion (Section 13). -/
theorem activeAfter_eq (hk : k ≤ n) :
    c'.activeAfter k = motionRecord e '' c.activeAfter k := by
  induction k with
  | zero => exact M.recordsOfDate_eq hk
  | succ k ih =>
    have hk' : k ≤ n := (Nat.le_succ k).trans hk
    rw [RepairCtx.activeAfter, RepairCtx.activeAfter, ih hk', M.recordsOfDate_eq hk,
      M.admittedWith_eq hk', staysFrom_image, image_union]

theorem admitted_eq (hk : k ≤ n) : c'.admitted k = motionGroup e '' c.admitted k := by
  unfold RepairCtx.admitted
  rw [M.activeAfter_eq hk, M.admittedWith_eq hk]

/-- **The new labels move by the motion** (Section 13). -/
theorem newLabels_eq (hk : k ≤ n) : c'.newLabels k = mapLabel e '' c.newLabels k := by
  ext β
  constructor
  · rintro ⟨γ', hγ, α', hα, rfl⟩
    rw [M.admitted_eq hk] at hγ
    obtain ⟨γ, hγ, rfl⟩ := hγ
    obtain ⟨α, hα, rfl⟩ := hα
    exact ⟨_, ⟨γ, hγ, α, hα, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨γ, hγ, α, hα, rfl⟩, rfl⟩
    exact ⟨motionGroup e γ, by rw [M.admitted_eq hk]; exact mem_image_of_mem _ hγ,
      motionCand e α, mem_image_of_mem _ hα, rfl⟩

theorem continuing_eq (hk : k ≤ n) :
    c'.continuing k = PendingEntry.mapCenters e '' c.continuing k := by
  have hstays : c'.stays k = motionRecord e '' c.stays k := by
    unfold RepairCtx.stays
    rw [M.activeAfter_eq hk, M.admitted_eq hk, staysFrom_image]
  have key (q : Record d) (y : PDE.Vec d) (r : ℝ) :
      (⟨PendingKind.cont, motionRecord e q, e y,
        (2.1 + 0.01 * (((k + 1 : ℕ) : ℝ) - (motionRecord e q).date)) * r⟩ : PendingEntry d) =
      PendingEntry.mapCenters e ⟨PendingKind.cont, q, y,
        (2.1 + 0.01 * (((k + 1 : ℕ) : ℝ) - q.date)) * r⟩ := by
    have howner : motionRecord e q =
        (PendingEntry.mapCenters e ⟨PendingKind.cont, q, y, 0⟩).owner := by
      change (⟨q.date, q.sites.map e.toEquiv.toEmbedding⟩ : Record d) =
        ⟨q.date, q.sites.image e⟩
      rw [Finset.map_eq_image]
      rfl
    rw [howner]
    rfl
  ext p
  constructor
  · rintro ⟨q', hq, y', r, hy, rfl⟩
    rw [hstays] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨y, rfl⟩ := e.surjective y'
    exact ⟨_, ⟨q, hq, y, r, (M.isLeastBallOf_iff q y r).mp hy, rfl⟩, (key q y r).symm⟩
  · rintro ⟨_, ⟨q, hq, y, r, hy, rfl⟩, rfl⟩
    exact ⟨motionRecord e q, by rw [hstays]; exact mem_image_of_mem _ hq, e y, r,
      (M.isLeastBallOf_iff q y r).mpr hy, (key q y r).symm⟩

theorem omissions_eq (hk : k ≤ n) :
    c'.omissions k = PendingEntry.mapCenters e '' c.omissions k := by
  have key (q : Record d) (α : CandBall d) :
      (⟨PendingKind.omit, motionRecord e q, (motionCand e α).center,
        6 * (cRad d * (motionCand e α).radius)⟩ : PendingEntry d) =
      PendingEntry.mapCenters e ⟨PendingKind.omit, q, α.center,
        6 * (cRad d * α.radius)⟩ := by
    have howner : motionRecord e q =
        (PendingEntry.mapCenters e ⟨PendingKind.omit, q, α.center, 0⟩).owner := by
      change (⟨q.date, q.sites.map e.toEquiv.toEmbedding⟩ : Record d) =
        ⟨q.date, q.sites.image e⟩
      rw [Finset.map_eq_image]
      rfl
    rw [howner]
    rfl
  have hcand : c'.candidates (c'.activeAfter k) k =
      motionCand e '' c.candidates (c.activeAfter k) k := by
    rw [M.activeAfter_eq hk, M.candidates_eq hk]
  have hveto (q : Record d) (α : CandBall d) :
      c'.Vetoes (c'.activeAfter k) k (motionRecord e q) (motionCand e α) ↔
        c.Vetoes (c.activeAfter k) k q α := by
    rw [M.activeAfter_eq hk, M.vetoes_iff hk]
  ext p
  constructor
  · rintro ⟨h9, α', hα, hq, q', hv, rfl⟩
    rw [hcand] at hα
    obtain ⟨α, hα, rfl⟩ := hα
    obtain ⟨q, rfl⟩ := (motionRecord e).surjective q'
    exact ⟨_, ⟨h9, α, hα, (qualifies_iff k α).mp hq, q, (hveto q α).mp hv, rfl⟩,
      (key q α).symm⟩
  · rintro ⟨_, ⟨h9, α, hα, hq, q, hv, rfl⟩, rfl⟩
    exact ⟨h9, motionCand e α, by rw [hcand]; exact mem_image_of_mem _ hα,
      (qualifies_iff k α).mpr hq, motionRecord e q, (hveto q α).mpr hv, (key q α).symm⟩

/-- **The pending family moves by the motion** (Section 13). -/
theorem pendingNext_eq (hk : k ≤ n) :
    c'.pendingNext k = PendingEntry.mapCenters e '' c.pendingNext k := by
  unfold RepairCtx.pendingNext
  rw [M.continuing_eq hk, M.omissions_eq hk, image_union]

end RecordsMotion

end IsotropicDrift.Construction

end
