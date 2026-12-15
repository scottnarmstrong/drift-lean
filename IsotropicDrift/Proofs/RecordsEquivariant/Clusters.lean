/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.Motion
public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Construction.Install

/-!
# Raw clusters, records, least balls and bases under a motion (`p.records`(v), step 1; Section 13)

If `cz` is the history `c` moved by `M` (stage by stage: holes, pending family, density values and
good events), then the failure sites, the raw clusters, the records, their least balls and bases of
`cz` are the moved ones of `c`. The data are the `MovedAt` clauses of one stage.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The lattice sites correspond: `ℓ` is a surjection with `ℓ(y) = e(y)` on points. -/
structure LatticeMap (M : Motion d) (ℓ : (Fin d → ℤ) → (Fin d → ℤ)) : Prop where
  surj : Function.Surjective ℓ
  point : ∀ y, latticePoint (ℓ y) = M.e (latticePoint y)

/-- The stage-`h` data of the history `cz` is the motion of that of `c`: holes, pending family,
labels, density values and good events (Section 13, "every step commutes"). -/
structure RepairCtx.MovedAt (M : Motion d) (ℓ : (Fin d → ℤ) → (Fin d → ℤ))
    (c cz : RepairCtx d) (h : ℕ) : Prop where
  holes : cz.holes h = M.moveHole '' c.holes h
  pending : (cz.st h).pending = M.movePending '' (c.st h).pending
  labels : (cz.st h).labels = mapLabel M.e '' (c.st h).labels
  rho : ∀ x, (cz.st h).fields.rho (M.e x) = (c.st h).fields.rho x
  good : ∀ w, cz.good h (ℓ w) ↔ c.good h w

namespace RepairCtx

variable {M : Motion d} {ℓ : (Fin d → ℤ) → (Fin d → ℤ)} {c cz : RepairCtx d} {h : ℕ}

theorem reflTransGen_equiv {α : Type*} (f : α ≃ α) (R R' : α → α → Prop)
    (hR : ∀ a b, R' (f a) (f b) ↔ R a b) (a b : α) :
    Relation.ReflTransGen R' (f a) (f b) ↔ Relation.ReflTransGen R a b := by
  constructor
  · intro hab
    have h1 := Relation.ReflTransGen.lift f.symm (fun x y hxy => (by
      have := (hR (f.symm x) (f.symm y)).1 (by simpa using hxy)
      exact this)) _ _ hab
    simpa only [Function.onFun, Equiv.symm_apply_apply] using h1
  · exact Relation.ReflTransGen.lift f (fun x y hxy => (hR x y).2 hxy) _ _

theorem failureSites_eq (hp : cz.p = c.p) (hl : LatticeMap M ℓ) (hm : c.MovedAt M ℓ cz h) :
    cz.failureSites h = M.e '' c.failureSites h := by
  ext x
  obtain ⟨x, rfl⟩ := M.e.surjective x
  rw [M.e.injective.mem_set_image]
  simp only [failureSites, mem_ofPred_eq]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨w, hx, hw⟩
      obtain ⟨y, rfl⟩ := hl.surj w
      refine ⟨y, M.e.injective ?_, fun hy => hw ((hm.good y).2 hy)⟩
      rw [hx, hl.point]
    · rintro ⟨w, hx, hw⟩
      exact ⟨ℓ w, by rw [hl.point, hx], fun hy => hw ((hm.good w).1 hy)⟩
  · constructor
    · rintro ⟨D, hD, hx, hdis, y, hy, hlt⟩
      rw [hm.holes] at hD
      obtain ⟨D, hD, rfl⟩ := hD
      refine ⟨D, hD, M.e.injective hx, ?_, ?_⟩
      · rw [hm.holes, hm.pending, ← M.image_pendingMaterial] at hdis
        change Disjoint (M.e '' D.carrier) _ at hdis
        rwa [disjoint_image_iff M.e.injective] at hdis
      · obtain ⟨y, hy, rfl⟩ := hy
        refine ⟨y, hy, ?_⟩
        rwa [hp, hm.rho] at hlt
    · rintro ⟨D, hD, hx, hdis, y, hy, hlt⟩
      refine ⟨M.moveHole D, ?_, congrArg M.e hx, ?_, M.e y, ⟨y, hy, rfl⟩, ?_⟩
      · rw [hm.holes]; exact mem_image_of_mem _ hD
      · rw [hm.holes, hm.pending, ← M.image_pendingMaterial]
        change Disjoint (M.e '' D.carrier) _
        rwa [disjoint_image_iff M.e.injective]
      · rwa [hp, hm.rho]

theorem bRad_eq (hp : cz.p = c.p) (h : ℕ) : cz.bRad h = c.bRad h := by
  unfold bRad
  rw [hp]

theorem aRad_eq (hp : cz.p = c.p) (h : ℕ) : cz.aRad h = c.aRad h := by
  unfold aRad
  rw [hp]

theorem adj_iff (hp : cz.p = c.p) (hl : LatticeMap M ℓ) (hm : c.MovedAt M ℓ cz h)
    (a b : PDE.Vec d) :
    (M.e a ∈ cz.failureSites h ∧ M.e b ∈ cz.failureSites h ∧
      PDE.vecEuclideanNorm (M.e a - M.e b) < 2 * cz.bRad h) ↔
    (a ∈ c.failureSites h ∧ b ∈ c.failureSites h ∧ PDE.vecEuclideanNorm (a - b) < 2 * c.bRad h) := by
  rw [failureSites_eq hp hl hm, M.e.injective.mem_set_image, M.e.injective.mem_set_image,
    M.dist_eq, bRad_eq hp]

theorem mem_rawSites_iff (hp : cz.p = c.p) (hl : LatticeMap M ℓ) (hm : c.MovedAt M ℓ cz h)
    (x₀ x : PDE.Vec d) :
    Relation.ReflTransGen (fun a a' => a ∈ cz.failureSites h ∧ a' ∈ cz.failureSites h ∧
      PDE.vecEuclideanNorm (a - a') < 2 * cz.bRad h) (M.e x₀) (M.e x) ↔
    Relation.ReflTransGen (fun a a' => a ∈ c.failureSites h ∧ a' ∈ c.failureSites h ∧
      PDE.vecEuclideanNorm (a - a') < 2 * c.bRad h) x₀ x :=
  reflTransGen_equiv M.e.toEquiv _ _ (adj_iff hp hl hm) x₀ x

theorem isRawSites_image (hp : cz.p = c.p) (hl : LatticeMap M ℓ) (hm : c.MovedAt M ℓ cz h)
    (S : Set (PDE.Vec d)) : cz.IsRawSites h (M.e '' S) ↔ c.IsRawSites h S := by
  have hF := failureSites_eq hp hl hm
  unfold IsRawSites
  constructor
  · rintro ⟨x₀, hx₀, hS⟩
    obtain ⟨x₀, rfl⟩ := M.e.surjective x₀
    rw [hF, M.e.injective.mem_set_image] at hx₀
    refine ⟨x₀, hx₀, ?_⟩
    ext x
    have := congrArg (fun T => M.e x ∈ T) hS
    simp only [eq_iff_iff, M.e.injective.mem_set_image, mem_ofPred_eq] at this
    rw [this, mem_ofPred_eq]
    exact mem_rawSites_iff hp hl hm x₀ x
  · rintro ⟨x₀, hx₀, hS⟩
    refine ⟨M.e x₀, by rw [hF]; exact mem_image_of_mem _ hx₀, ?_⟩
    ext x
    obtain ⟨x, rfl⟩ := M.e.surjective x
    rw [M.e.injective.mem_set_image, hS, mem_ofPred_eq, mem_ofPred_eq]
    exact (mem_rawSites_iff hp hl hm x₀ x).symm

theorem clusterSet_image (hp : cz.p = c.p) (S : Set (PDE.Vec d)) :
    cz.clusterSet h (M.e '' S) = M.e '' c.clusterSet h S := by
  unfold clusterSet
  rw [image_iUnion₂, biUnion_image, bRad_eq hp]
  exact iUnion₂_congr fun x _ => (M.image_eBall x _).symm

theorem cluster_move (hp : cz.p = c.p) (q : Record d) :
    cz.cluster (M.moveRecord q) = M.e '' c.cluster q := by
  unfold cluster
  rw [M.moveRecord_date, M.coe_moveRecord_sites]
  exact clusterSet_image hp _

theorem isRecord_move (hp : cz.p = c.p) (hl : LatticeMap M ℓ) (hm : c.MovedAt M ℓ cz h)
    (q : Record d) (hq : q.date = h) : cz.IsRecord (M.moveRecord q) ↔ c.IsRecord q := by
  subst hq
  unfold IsRecord
  rw [M.moveRecord_date, M.coe_moveRecord_sites, cluster_move hp, isRawSites_image hp hl hm]
  refine and_congr Iff.rfl ?_
  rw [aRad_eq hp]
  constructor
  · intro H y hy y' hy'
    have := H (M.e y) ⟨y, hy, rfl⟩ (M.e y') ⟨y', hy', rfl⟩
    rwa [M.dist_eq] at this
  · rintro H _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    rw [M.dist_eq]
    exact H y hy y' hy'

theorem isLeastBallOf_move (hp : cz.p = c.p) (q : Record d) (y : PDE.Vec d) (r : ℝ) :
    cz.IsLeastBallOf (M.moveRecord q) (M.e y) r ↔ c.IsLeastBallOf q y r := by
  unfold IsLeastBallOf
  rw [cluster_move hp]
  exact M.isMinEnclosingBall_image _ _ _

theorem image_recordBase (q : Record d) (t : ℕ) (y : PDE.Vec d) (r : ℝ) :
    M.e '' recordBase q t y r = recordBase (M.moveRecord q) t (M.e y) r := by
  unfold recordBase
  rw [M.image_eBall]
  rfl

theorem isBase_move (hp : cz.p = c.p) (q : Record d) (t : ℕ) (B : Set (PDE.Vec d)) :
    cz.IsBase (M.moveRecord q) t (M.e '' B) ↔ c.IsBase q t B := by
  unfold IsBase
  constructor
  · rintro ⟨y, r, hy, hB⟩
    obtain ⟨y, rfl⟩ := M.e.surjective y
    rw [isLeastBallOf_move hp] at hy
    refine ⟨y, r, hy, ?_⟩
    rw [← image_recordBase (M := M)] at hB
    exact M.e.injective.image_injective hB
  · rintro ⟨y, r, hy, hB⟩
    refine ⟨M.e y, r, (isLeastBallOf_move hp q y r).2 hy, ?_⟩
    rw [hB, image_recordBase (M := M)]

theorem recordsOfDate_eq (hp : cz.p = c.p) (hl : LatticeMap M ℓ) (hm : c.MovedAt M ℓ cz h) :
    cz.recordsOfDate h = M.moveRecord '' c.recordsOfDate h := by
  ext q'
  obtain ⟨q, rfl⟩ := M.moveRecord_surjective q'
  rw [M.moveRecord_injective.mem_set_image]
  unfold recordsOfDate
  simp only [mem_ofPred_eq, M.moveRecord_date]
  exact and_congr_right fun hq => isRecord_move hp hl hm q hq

end RepairCtx

end IsotropicDrift.Construction

end
