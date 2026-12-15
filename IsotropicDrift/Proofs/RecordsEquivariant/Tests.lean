/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.Geometry

/-!
# The admission tests (T1)–(T3) under a motion (`p.records`(v), step 3; Section 13)

The cutoffs `φ_α`, `θ_γ` move with the labels. (T1) is moved by the moved records; (T2) and (T3)
are moved when the incoming residual `e'_t` has the same norm along the motion, almost everywhere.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace Motion

variable (M : Motion d)

theorem map_restrict_image (S : Set (PDE.Vec d)) :
    Measure.map M.e (volume.restrict S) = volume.restrict (M.e '' S) :=
  (M.measurePreserving.restrict_image_emb M.e.measurableEmbedding S).map_eq

theorem eLpNorm_restrict_image (f : PDE.Vec d → ℝ) (p : ENNReal) (S : Set (PDE.Vec d)) :
    eLpNorm f p (volume.restrict (M.e '' S)) = eLpNorm (f ∘ M.e) p (volume.restrict S) := by
  rw [← M.map_restrict_image]
  exact M.e.measurableEmbedding.eLpNorm_map_measure

theorem ae_restrict_image_iff (P : PDE.Vec d → Prop) (S : Set (PDE.Vec d)) :
    (∀ᵐ x ∂volume.restrict (M.e '' S), P x) ↔ ∀ᵐ x ∂volume.restrict S, P (M.e x) := by
  rw [← M.map_restrict_image]
  exact M.e.measurableEmbedding.ae_map_iff

end Motion

namespace RepairCtx

variable {M : Motion d} {ℓ : (Fin d → ℤ) → (Fin d → ℤ)} {c cz : RepairCtx d} {n : ℕ}

theorem phi_move (hp : cz.p = c.p) (hlab : (cz.st n).labels = mapLabel M.e '' (c.st n).labels)
    (α : CandBall d) (x : PDE.Vec d) :
    cz.phi n (M.moveCand α) (M.e x) = c.phi n α x := by
  unfold phi
  rw [hlab, hp]
  have := M.distN_move c.p (c.st n).labels x α.center
  change min 1 (max (3.92 * (cRad d * α.radius) -
      distN c.p (mapLabel M.e '' (c.st n).labels) (M.e x) (M.e α.center)) 0 /
      (0.42 * (cRad d * α.radius))) = _
  rw [this]

theorem theta_move (hp : cz.p = c.p) (hlab : (cz.st n).labels = mapLabel M.e '' (c.st n).labels)
    (γ : GroupBall d) (x : PDE.Vec d) :
    cz.theta n (M.moveGroup γ) (M.e x) = c.theta n γ x := by
  unfold theta
  change 1 - ∏ᶠ α ∈ M.moveCand '' γ.ancestry, (1 - cz.phi n α (M.e x)) = _
  rw [finprod_mem_image (M.moveCand_injective.injOn)]
  simp only [phi_move hp hlab]

theorem T1_move (hp : cz.p = c.p) (hl : LatticeMap M ℓ)
    (hm : ∀ h ≤ n, c.MovedAt M ℓ cz h) (γ : GroupBall d) :
    cz.T1 n (M.moveGroup γ) ↔ c.T1 n γ := by
  unfold T1
  refine forall_congr' fun h => imp_congr_right fun h1 => imp_congr_right fun h2 => ?_
  have hset : {q ∈ cz.recordsOfDate h | (cz.cluster q ∩
      cube (M.moveGroup γ).center (3 * cz.p.S.r (n + 1))).Nonempty} =
      M.moveRecord '' {q ∈ c.recordsOfDate h | (c.cluster q ∩
        cube γ.center (3 * c.p.S.r (n + 1))).Nonempty} := by
    rw [recordsOfDate_eq hp hl (hm h (by omega)), hp]
    ext q'
    obtain ⟨q, rfl⟩ := M.moveRecord_surjective q'
    rw [mem_ofPred_eq, M.moveRecord_injective.mem_set_image, M.moveRecord_injective.mem_set_image,
      mem_ofPred_eq]
    refine and_congr Iff.rfl ?_
    rw [cluster_move hp]
    change (M.e '' c.cluster q ∩ cube (M.e γ.center) (3 * c.p.S.r (n + 1))).Nonempty ↔ _
    rw [← M.cube_image, ← image_inter M.e.injective, image_nonempty]
  rw [hset, M.moveRecord_injective.encard_image, hp]

/-- The incoming residual has the same norm along the motion, almost everywhere. -/
def NormMoved (M : Motion d) (c cz : RepairCtx d) (n : ℕ) : Prop :=
  ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
    PDE.vecEuclideanNorm (cz.eNew n (M.e x)) = PDE.vecEuclideanNorm (c.eNew n x)

theorem T2_move (hp : cz.p = c.p) (hlab : (cz.st n).labels = mapLabel M.e '' (c.st n).labels)
    (hE : NormMoved M c cz n) (γ : GroupBall d) : cz.T2 n (M.moveGroup γ) ↔ c.T2 n γ := by
  unfold T2
  rw [M.coreExterior_move, M.eLpNorm_restrict_image, hp]
  have : ((fun x => PDE.vecEuclideanNorm (cz.theta n (M.moveGroup γ) x • cz.eNew n x)) ∘ M.e)
      =ᵐ[volume.restrict (coreExterior γ)] fun x => PDE.vecEuclideanNorm (c.theta n γ x • c.eNew n x) := by
    filter_upwards [ae_restrict_of_ae hE] with x hx
    simp only [Function.comp, theta_move hp hlab, PDE.vecEuclideanNorm_smul, hx]
  rw [eLpNorm_congr_ae this]

theorem oldObstacle_move
    (hlab : (cz.st n).labels = mapLabel M.e '' (c.st n).labels)
    (hgen : ∀ β ∈ (c.st n).labels, β.generation ≤ n) :
    oldObstacle cz.p (cz.st n).labels = M.e '' oldObstacle c.p (c.st n).labels := by
  unfold oldObstacle
  rw [hlab]
  exact M.image_oldObstacleSet _ n hgen

theorem T3_move (hp : cz.p = c.p) (hlab : (cz.st n).labels = mapLabel M.e '' (c.st n).labels)
    (hgen : ∀ β ∈ (c.st n).labels, β.generation ≤ n)
    (hE : NormMoved M c cz n) (γ : GroupBall d) : cz.T3 n (M.moveGroup γ) ↔ c.T3 n γ := by
  unfold T3
  have hobs := oldObstacle_move hlab hgen
  rw [hobs, M.coreExterior_move, M.groupCores_move, ← image_inter M.e.injective,
    M.ae_restrict_image_iff, hp]
  refine and_congr ?_ ?_
  · refine Filter.eventually_congr ?_
    filter_upwards [ae_restrict_of_ae hE] with x hx
    rw [← PDE.vecEuclideanNorm_eq_zero_iff, ← PDE.vecEuclideanNorm_eq_zero_iff (x := c.theta n γ x • c.eNew n x),
      PDE.vecEuclideanNorm_smul, PDE.vecEuclideanNorm_smul, theta_move hp hlab, hx]
  · generalize oldObstacle c.p (c.st n).labels = O
    rw [Set.forall_mem_image]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    change (∀ x ∈ M.e '' O ∩ (closedEBall (M.e a.center) (4 * a.radius) \ eBall (M.e a.center) (2 * a.radius)),
      ∀ y ∈ connectedComponentIn (M.e '' O) x, ∀ y' ∈ connectedComponentIn (M.e '' O) x,
        PDE.vecEuclideanNorm (y - y') ≤ min (gammaStar c.p.S)
          (c.p.S.r (n + 1 - 9) ^ (-(0.25 * c.p.K.tau c.p.α))) * a.radius) ↔ _
    constructor
    · intro H x hx y hy y' hy'
      have hxe : M.e x ∈ M.e '' O ∩ (closedEBall (M.e a.center) (4 * a.radius) \
          eBall (M.e a.center) (2 * a.radius)) :=
        ⟨mem_image_of_mem _ hx.1, (M.mem_closedEBall_iff _ _ _).2 hx.2.1,
          fun h => hx.2.2 ((M.mem_eBall_iff _ _ _).1 h)⟩
      have hc := M.e.image_connectedComponentIn hx.1
      have := H (M.e x) hxe (M.e y) (hc ▸ mem_image_of_mem _ hy) (M.e y')
        (hc ▸ mem_image_of_mem _ hy')
      rwa [M.dist_eq] at this
    · intro H x hx y hy y' hy'
      obtain ⟨x, hxO, rfl⟩ := hx.1
      have hc := M.e.image_connectedComponentIn hxO
      rw [← hc] at hy hy'
      obtain ⟨y, hy, rfl⟩ := hy
      obtain ⟨y', hy', rfl⟩ := hy'
      rw [M.dist_eq]
      exact H x ⟨hxO, (M.mem_closedEBall_iff _ _ _).1 hx.2.1,
        fun h => hx.2.2 ((M.mem_eBall_iff _ _ _).2 h)⟩ y hy y' hy'

end RepairCtx

end IsotropicDrift.Construction

end
