/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Proofs.RecordsLocal.MergeMotion
import IsotropicDrift.Foundations.RunObligations.HoleCovariance

/-!
# Two repair histories related by a motion: holes, records (`p.records`(v), Section 13)

`RecordsMotion n c c' e` says that the data read by the steps `0, …, n` of the history `c'` are
the data of the history `c` moved by the Euclidean motion `e`. Under it the holes, pending
material, failure sites, raw clusters, records and bases move by `e`.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The record moved by `e`: the same date, the sites moved. -/
def motionRecord (e : PDE.Vec d ≃ₜ PDE.Vec d) : Record d ≃ Record d where
  toFun q := ⟨q.date, q.sites.map e.toEquiv.toEmbedding⟩
  invFun q := ⟨q.date, q.sites.map e.toEquiv.symm.toEmbedding⟩
  left_inv q := by
    cases q
    simp [Finset.map_map]
  right_inv q := by
    cases q
    simp [Finset.map_map]

/-- The label moved by `e`. -/
def motionLabel (e : PDE.Vec d ≃ₜ PDE.Vec d) : Label d ≃ Label d where
  toFun := mapLabel e
  invFun := mapLabel e.symm
  left_inv β := by
    cases β
    simp [mapLabel]
  right_inv β := by
    cases β
    simp [mapLabel]

/-- The hole moved by `e`. -/
def motionHole (e : PDE.Vec d ≃ₜ PDE.Vec d) (D : Hole d) : Hole d :=
  ⟨e '' D.carrier, e D.rootCenter, D.rootRadius⟩

/-- Core balls moved by `e`. -/
def motionCore (e : PDE.Vec d ≃ₜ PDE.Vec d) : CoreBall d ≃ CoreBall d :=
  motionBall e (Equiv.sumCongr (motionRecord e) (motionLabel e))

/-- Candidates moved by `e`. -/
def motionCand (e : PDE.Vec d ≃ₜ PDE.Vec d) : CandBall d ≃ CandBall d :=
  motionBall e (motionCore e)

/-- Groups moved by `e`. -/
def motionGroup (e : PDE.Vec d ≃ₜ PDE.Vec d) : GroupBall d ≃ GroupBall d :=
  motionBall e (motionCand e)

/-- The data read by the steps `0, …, n` of `c'` are those of `c` moved by the motion `e`
(Section 13). `e` preserves the Euclidean distance, the cubes, the volume and the integer lattice;
the residual of the updated pair is only compared through its Euclidean norm, a.e. -/
structure RecordsMotion (n : ℕ) (c c' : RepairCtx d) (e : PDE.Vec d ≃ₜ PDE.Vec d) : Prop where
  p : c'.p = c.p
  norm : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y)
  image_cube : ∀ x r, e '' cube x r = cube (e x) r
  preserving : MeasurePreserving e volume volume
  lattice : ∀ w : Fin d → ℤ, ∃ w' : Fin d → ℤ, latticePoint w' = e (latticePoint w)
  lattice_symm : ∀ w' : Fin d → ℤ, ∃ w : Fin d → ℤ, latticePoint w' = e (latticePoint w)
  good : ∀ h ≤ n, ∀ w w', latticePoint w' = e (latticePoint w) → (c'.good h w' ↔ c.good h w)
  labels : ∀ h ≤ n, (c'.st h).labels = mapLabel e '' (c.st h).labels
  pending : ∀ h ≤ n, (c'.st h).pending = PendingEntry.mapCenters e '' (c.st h).pending
  rho : ∀ h ≤ n, ∀ x, (c'.st h).fields.rho (e x) = (c.st h).fields.rho x
  generation : ∀ h ≤ n, ∀ β ∈ (c.st h).labels, β.generation ≤ h
  residual : ∀ h ≤ n, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
    PDE.vecEuclideanNorm (c'.eNew h (e x)) = PDE.vecEuclideanNorm (c.eNew h x)

namespace RecordsMotion

variable {n h : ℕ} {c c' : RepairCtx d} {e : PDE.Vec d ≃ₜ PDE.Vec d}
  (M : RecordsMotion n c c' e)

include M

theorem image_eBall (x : PDE.Vec d) (r : ℝ) : e '' eBall x r = eBall (e x) r :=
  motion_image_eBall M.norm x r

theorem bRad_eq (h : ℕ) : c'.bRad h = c.bRad h :=
  congrArg (fun q : ConstructionParams d => 66 * Real.sqrt d * q.S.r h) M.p

theorem aRad_eq (h : ℕ) : c'.aRad h = c.aRad h :=
  congrArg (fun q : ConstructionParams d =>
    262 * Real.sqrt d * (q.S.capN (h + 8) : ℝ) * q.S.r h) M.p

theorem holes_eq (hh : h ≤ n) : c'.holes h = motionHole e '' c.holes h := by
  change holeSet (c'.st h).labels = motionHole e '' holeSet (c.st h).labels
  rw [M.labels h hh]
  exact holeSet_image e M.norm _ h (M.generation h hh)

theorem region_eq (D : Set (Hole d)) (B : Set (PDE.Vec d)) :
    region (motionHole e '' D) (e '' B) = e '' region D B := by
  have hD (H : Hole d) :
      (eBall (e H.rootCenter) (1.85 * H.rootRadius) ∩ e '' B).Nonempty ↔
        (eBall H.rootCenter (1.85 * H.rootRadius) ∩ B).Nonempty := by
    rw [← M.image_eBall, ← image_inter e.injective, image_nonempty]
  simp only [region, image_union, image_iUnion, biUnion_image]
  refine congrArg _ (iUnion₂_congr fun H _ => ?_)
  exact iUnion_congr_Prop (hD H) fun _ => rfl

theorem regionAt_eq (hh : h ≤ n) (B : Set (PDE.Vec d)) :
    c'.regionAt h (e '' B) = e '' c.regionAt h B := by
  unfold RepairCtx.regionAt
  rw [M.holes_eq hh, M.region_eq]

theorem pendingMaterial_eq (hh : h ≤ n) :
    pendingMaterial (c'.holes h) (c'.st h).pending =
      e '' pendingMaterial (c.holes h) (c.st h).pending := by
  rw [M.holes_eq hh, M.pending h hh]
  simp only [pendingMaterial, image_iUnion, biUnion_image]
  refine iUnion₂_congr fun p _ => ?_
  change region (motionHole e '' c.holes h) (eBall (e p.baseCenter) p.baseRadius) = _
  rw [← M.image_eBall, M.region_eq]

theorem failureSites_eq (hh : h ≤ n) : c'.failureSites h = e '' c.failureSites h := by
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [e.injective.mem_set_image]
  refine or_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨w', hw', hg⟩
    obtain ⟨w, hw⟩ := M.lattice_symm w'
    refine ⟨w, e.injective (hw'.trans hw), fun h' => hg ((M.good h hh w w' hw).mpr h')⟩
  · rintro ⟨w, hw, hg⟩
    obtain ⟨w', hw'⟩ := M.lattice w
    exact ⟨w', by rw [hw, hw'], fun h' => hg ((M.good h hh w w' hw').mp h')⟩
  · rw [M.pendingMaterial_eq hh, M.holes_eq hh, M.p]
    simp only [exists_mem_image]
    refine exists_congr fun D => and_congr_right fun _ => and_congr e.injective.eq_iff
      (and_congr (disjoint_image_iff e.injective) ?_)
    change (∃ y ∈ e '' D.carrier, _) ↔ _
    simp only [exists_mem_image, M.rho h hh]

theorem clusterSet_eq (h : ℕ) (S : Set (PDE.Vec d)) :
    c'.clusterSet h (e '' S) = e '' c.clusterSet h S := by
  simp only [RepairCtx.clusterSet, biUnion_image, image_iUnion, M.bRad_eq, ← M.image_eBall]

theorem isRawSites_iff (hh : h ≤ n) (S : Set (PDE.Vec d)) :
    c'.IsRawSites h (e '' S) ↔ c.IsRawSites h S := by
  have hF := M.failureSites_eq hh
  have hedge (a b : PDE.Vec d) :
      (e a ∈ c'.failureSites h ∧ e b ∈ c'.failureSites h ∧
        PDE.vecEuclideanNorm (e a - e b) < 2 * c'.bRad h) ↔
      (a ∈ c.failureSites h ∧ b ∈ c.failureSites h ∧
        PDE.vecEuclideanNorm (a - b) < 2 * c.bRad h) := by
    rw [hF, e.injective.mem_set_image, e.injective.mem_set_image, M.norm, M.bRad_eq]
  have hreach (a b : PDE.Vec d) :
      Relation.ReflTransGen (fun a a' => a ∈ c'.failureSites h ∧ a' ∈ c'.failureSites h ∧
        PDE.vecEuclideanNorm (a - a') < 2 * c'.bRad h) (e a) (e b) ↔
      Relation.ReflTransGen (fun a a' => a ∈ c.failureSites h ∧ a' ∈ c.failureSites h ∧
        PDE.vecEuclideanNorm (a - a') < 2 * c.bRad h) a b := by
    constructor
    · intro hr
      have h' := Relation.ReflTransGen.lift (p := fun a a' => a ∈ c.failureSites h ∧
          a' ∈ c.failureSites h ∧ PDE.vecEuclideanNorm (a - a') < 2 * c.bRad h) e.symm
        (fun u v huv => by
          obtain ⟨u, rfl⟩ := e.surjective u
          obtain ⟨v, rfl⟩ := e.surjective v
          change e.symm (e u) ∈ _ ∧ e.symm (e v) ∈ _ ∧ _
          simp only [e.symm_apply_apply]
          exact (hedge u v).mp huv) _ _ hr
      change Relation.ReflTransGen _ (e.symm (e a)) (e.symm (e b)) at h'
      rwa [e.symm_apply_apply, e.symm_apply_apply] at h'
    · intro hr
      exact Relation.ReflTransGen.lift e (fun u v huv => (hedge u v).mpr huv) _ _ hr
  unfold RepairCtx.IsRawSites
  have hset (x₀ : PDE.Vec d) :
      (e '' S = {x | Relation.ReflTransGen (fun a a' => a ∈ c'.failureSites h ∧
        a' ∈ c'.failureSites h ∧ PDE.vecEuclideanNorm (a - a') < 2 * c'.bRad h) (e x₀) x}) ↔
      S = {x | Relation.ReflTransGen (fun a a' => a ∈ c.failureSites h ∧
        a' ∈ c.failureSites h ∧ PDE.vecEuclideanNorm (a - a') < 2 * c.bRad h) x₀ x} := by
    have himage : {x | Relation.ReflTransGen (fun a a' => a ∈ c'.failureSites h ∧
        a' ∈ c'.failureSites h ∧ PDE.vecEuclideanNorm (a - a') < 2 * c'.bRad h) (e x₀) x} =
        e '' {x | Relation.ReflTransGen (fun a a' => a ∈ c.failureSites h ∧
          a' ∈ c.failureSites h ∧ PDE.vecEuclideanNorm (a - a') < 2 * c.bRad h) x₀ x} := by
      ext x
      obtain ⟨x, rfl⟩ := e.surjective x
      rw [e.injective.mem_set_image]
      exact hreach x₀ x
    rw [himage]
    exact e.injective.image_injective.eq_iff
  constructor
  · rintro ⟨x₀, hx₀, hS⟩
    obtain ⟨x₀, rfl⟩ := e.surjective x₀
    rw [hF, e.injective.mem_set_image] at hx₀
    exact ⟨x₀, hx₀, (hset x₀).mp hS⟩
  · rintro ⟨x₀, hx₀, hS⟩
    exact ⟨e x₀, by rw [hF]; exact mem_image_of_mem _ hx₀, (hset x₀).mpr hS⟩

omit M in
theorem coe_motionRecord_sites (q : Record d) :
    ((motionRecord e q).sites : Set (PDE.Vec d)) = e '' (q.sites : Set (PDE.Vec d)) :=
  Finset.coe_map _ _

theorem cluster_eq (q : Record d) : c'.cluster (motionRecord e q) = e '' c.cluster q := by
  unfold RepairCtx.cluster
  rw [coe_motionRecord_sites]
  exact M.clusterSet_eq _ _

theorem isRecord_iff {q : Record d} (hq : q.date ≤ n) :
    c'.IsRecord (motionRecord e q) ↔ c.IsRecord q := by
  refine and_congr ?_ ?_
  · rw [coe_motionRecord_sites]
    exact M.isRawSites_iff hq _
  · change (∀ y ∈ c'.cluster (motionRecord e q), ∀ y' ∈ c'.cluster (motionRecord e q),
      PDE.vecEuclideanNorm (y - y') ≤ c'.aRad q.date) ↔ _
    simp only [M.cluster_eq, forall_mem_image, M.norm, M.aRad_eq]

theorem recordsOfDate_eq (hh : h ≤ n) :
    c'.recordsOfDate h = motionRecord e '' c.recordsOfDate h := by
  ext q
  obtain ⟨q, rfl⟩ := (motionRecord e).surjective q
  rw [(motionRecord e).injective.mem_set_image]
  change (q.date = h ∧ c'.IsRecord (motionRecord e q)) ↔ (q.date = h ∧ c.IsRecord q)
  exact and_congr_right fun hq => M.isRecord_iff (hq.le.trans hh)

theorem isLeastBallOf_iff (q : Record d) (y : PDE.Vec d) (r : ℝ) :
    c'.IsLeastBallOf (motionRecord e q) (e y) r ↔ c.IsLeastBallOf q y r := by
  unfold RepairCtx.IsLeastBallOf
  rw [M.cluster_eq]
  exact motion_minEnclosingBall M.norm _ _ _

theorem recordBase_eq (q : Record d) (t : ℕ) (y : PDE.Vec d) (r : ℝ) :
    recordBase (motionRecord e q) t (e y) r = e '' recordBase q t y r :=
  (M.image_eBall _ _).symm

theorem isBase_iff (q : Record d) (t : ℕ) (B : Set (PDE.Vec d)) :
    c'.IsBase (motionRecord e q) t (e '' B) ↔ c.IsBase q t B := by
  constructor
  · rintro ⟨y, r, hy, hB⟩
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [M.recordBase_eq] at hB
    exact ⟨y, r, (M.isLeastBallOf_iff q y r).mp hy, e.injective.image_injective hB⟩
  · rintro ⟨y, r, hy, rfl⟩
    exact ⟨e y, r, (M.isLeastBallOf_iff q y r).mpr hy, (M.recordBase_eq q t y r).symm⟩

theorem exists_isBase_iff (q : Record d) (t : ℕ) (P : Set (PDE.Vec d) → Prop) :
    (∃ B, c'.IsBase (motionRecord e q) t B ∧ P B) ↔ ∃ B, c.IsBase q t B ∧ P (e '' B) := by
  constructor
  · rintro ⟨B, hB, hP⟩
    obtain ⟨B, rfl⟩ := e.surjective.image_surjective B
    exact ⟨B, (M.isBase_iff q t B).mp hB, hP⟩
  · rintro ⟨B, hB, hP⟩
    exact ⟨e '' B, (M.isBase_iff q t B).mpr hB, hP⟩

end RecordsMotion

end IsotropicDrift.Construction

end
