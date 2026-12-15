/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Covariance of the rebuilding relation under affine isometries
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private def mapTrial (e : PDE.Vec d ≃ₜ PDE.Vec d) : (PDE.Vec d × ℝ) ≃ (PDE.Vec d × ℝ) :=
  e.toEquiv.prodCongr (Equiv.refl ℝ)

private def mapLBall (e : PDE.Vec d ≃ₜ PDE.Vec d) : LBall d ≃ LBall d where
  toFun := mapBall e
  invFun := mapBall e.symm
  left_inv B := by cases B with | mk β x r => cases β; simp [mapBall, mapLabel]
  right_inv B := by cases B with | mk β x r => cases β; simp [mapBall, mapLabel]

section

variable (e : PDE.Vec d ≃ₜ PDE.Vec d)
variable (L : PDE.Vec d →ₗ[ℝ] PDE.Vec d)
variable (hsub : ∀ x y, e x - e y = L (x - y))
variable (hnorm : ∀ x, PDE.vecEuclideanNorm (L x) = PDE.vecEuclideanNorm x)

include hsub hnorm

private theorem image_trialBall (x : PDE.Vec d) (r : ℝ) :
    e '' eBall x r = eBall (e x) r := by
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  change PDE.vecEuclideanNorm (y - x) < r ↔ PDE.vecEuclideanNorm (e y - e x) < r
  rw [hsub, hnorm]

private theorem image_trialUnion (U : Set (LBall d)) :
    e '' ballsUnion U = ballsUnion (mapBall e '' U) := by
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  simp only [ballsUnion, mem_iUnion, exists_prop, exists_mem_image]
  apply exists_congr
  intro B
  have hb : (mapBall e B).ball = e '' B.ball :=
    (image_trialBall e L hsub hnorm B.center B.radius).symm
  rw [hb, e.injective.mem_set_image]

private theorem mapped_subset_iff (U : Set (LBall d)) (p : PDE.Vec d) (r : ℝ) :
    eBall (e p) r ⊆ ballsUnion (mapBall e '' U) ↔ eBall p r ⊆ ballsUnion U := by
  rw [← image_trialBall e L hsub hnorm, ← image_trialUnion e L hsub hnorm,
    image_subset_image_iff e.injective]

private theorem mapped_contact (U : Set (LBall d)) (q : PDE.Vec d × ℝ) :
    contactBalls (mapBall e '' U) (mapTrial e q) = mapBall e '' contactBalls U q := by
  ext B
  obtain ⟨B, rfl⟩ := (mapLBall e).surjective B
  change mapLBall e B ∈ contactBalls (mapLBall e '' U) (mapTrial e q) ↔
    mapLBall e B ∈ mapLBall e '' contactBalls U q
  rw [(mapLBall e).injective.mem_set_image]
  unfold contactBalls
  change (mapLBall e B ∈ mapLBall e '' U ∧
    (frontier (mapLBall e B).ball ∩ frontier (ballsUnion (mapBall e '' U)) ∩
      eBall (e q.1) (10 * Real.sqrt d * q.2)).Nonempty) ↔ _
  rw [(mapLBall e).injective.mem_set_image]
  have hb : (mapLBall e B).ball = e '' B.ball :=
    (image_trialBall e L hsub hnorm B.center B.radius).symm
  rw [hb, ← image_trialUnion e L hsub hnorm, ← e.image_frontier, ← e.image_frontier]
  rw [← image_trialBall e L hsub hnorm, ← image_inter e.injective, ← image_inter e.injective,
    image_nonempty, mem_ofPred_eq]

private theorem mapped_near (U : Set (LBall d)) (q : PDE.Vec d × ℝ) :
    nearBalls (mapBall e '' U) (mapTrial e q) = mapBall e '' nearBalls U q := by
  ext B
  obtain ⟨B, rfl⟩ := (mapLBall e).surjective B
  change mapLBall e B ∈ nearBalls (mapBall e '' U) (mapTrial e q) ↔
    mapLBall e B ∈ mapLBall e '' nearBalls U q
  rw [(mapLBall e).injective.mem_set_image]
  unfold nearBalls
  change (_ ∧ ((mapLBall e B).ball ∩ eBall (e q.1) (2.5 * q.2)).Nonempty) ↔ _
  rw [mapped_contact e L hsub hnorm]
  change (mapLBall e B ∈ mapLBall e '' contactBalls U q ∧ _) ↔ _
  rw [(mapLBall e).injective.mem_set_image]
  have hb : (mapLBall e B).ball = e '' B.ball :=
    (image_trialBall e L hsub hnorm B.center B.radius).symm
  rw [hb, ← image_trialBall e L hsub hnorm, ← image_inter e.injective, image_nonempty, mem_ofPred_eq]

private theorem mapped_retained_iff (U : Set (LBall d)) (q : PDE.Vec d × ℝ) :
    IsRetainedTrial (mapBall e '' U) (mapTrial e q) ↔ IsRetainedTrial U q := by
  unfold IsRetainedTrial
  change (¬ eBall (e q.1) q.2 ⊆ _ ∧ _) ↔ _
  rw [mapped_subset_iff e L hsub hnorm, mapped_near e L hsub hnorm]
  simp only [forall_mem_image]
  change (_ ∧ ∀ B ∈ nearBalls U q,
    -(varthetaD d * q.2) ≤ B.radius - PDE.vecEuclideanNorm (e q.1 - e B.center)) ↔ _
  simp only [hsub, hnorm]

private theorem mapped_hull (U : Set (LBall d)) (q : PDE.Vec d × ℝ) :
    convexHull ℝ ((fun B : LBall d => unitNormal B.center (mapTrial e q).1) ''
        contactBalls (mapBall e '' U) (mapTrial e q)) =
      L '' convexHull ℝ ((fun B : LBall d => unitNormal B.center q.1) '' contactBalls U q) := by
  rw [mapped_contact e L hsub hnorm, L.image_convexHull, image_image, image_image]
  congr 1
  apply congrArg (fun (f : LBall d → PDE.Vec d) => f '' contactBalls U q)
  funext B
  change unitNormal (e B.center) (e q.1) = L (unitNormal B.center q.1)
  rw [unitNormal, unitNormal, hsub, hnorm, map_smul]

private theorem mapped_move_iff (U : Set (LBall d)) (q q' : PDE.Vec d × ℝ) :
    MoveStep (mapBall e '' U) (mapTrial e q) (mapTrial e q') ↔ MoveStep U q q' := by
  have hcenter (a p x : PDE.Vec d) : e x = e p - L a ↔ x = p - a := by
    have h : e (p - a) = e p - L a := by
      have heq := hsub p (p - a)
      rw [sub_sub_cancel] at heq
      rw [← heq, sub_sub_cancel]
    rw [← h, e.injective.eq_iff]
  have hnz (x : PDE.Vec d) : L x ≠ 0 ↔ x ≠ 0 := by
    exact not_congr ((PDE.vecEuclideanNorm_eq_zero_iff (x := L x)).symm.trans
      ((congrArg (· = 0) (hnorm x)).to_iff.trans PDE.vecEuclideanNorm_eq_zero_iff))
  unfold MoveStep
  change (¬ eBall (e q.1) q.2 ⊆ _ ∧ _) ↔ _
  rw [mapped_subset_iff e L hsub hnorm, mapped_near e L hsub hnorm,
    mapped_hull e L hsub hnorm, mapped_contact e L hsub hnorm]
  simp only [exists_mem_image, forall_mem_image]
  change (_ ∧ (∃ B ∈ nearBalls U q,
    B.radius - PDE.vecEuclideanNorm (e q.1 - e B.center) < _) ∧
    (∀ B ∈ contactBalls U q, e q.1 ≠ e B.center) ∧
    ∃ v ∈ convexHull ℝ _, L v ≠ 0 ∧
      (∀ w ∈ convexHull ℝ _, PDE.vecEuclideanNorm (L v) ≤ PDE.vecEuclideanNorm (L w)) ∧
      e q'.1 = e q.1 - _ • ((PDE.vecEuclideanNorm (L v))⁻¹ • L v) ∧ _) ↔ _
  simp only [hsub, hnorm, e.injective.ne_iff, hnz, ← map_smul, hcenter]
  rfl

private theorem mapped_chain_iff (U : Set (LBall d)) (start q : PDE.Vec d × ℝ) (k : ℕ) :
    MoveChain (mapBall e '' U) (mapTrial e start) k (mapTrial e q) ↔
      MoveChain U start k q := by
  constructor
  · intro h
    have unfoldChain : ∀ {j t}, MoveChain (mapBall e '' U) (mapTrial e start) j t →
        MoveChain U start j ((mapTrial e).symm t) := by
      intro j t ht
      induction ht with
      | zero => simpa only [Equiv.symm_apply_apply] using MoveChain.zero
      | @succ j t t' _ hstep ih =>
        apply MoveChain.succ ih
        apply (mapped_move_iff e L hsub hnorm _ _ _).mp
        simpa only [Equiv.apply_symm_apply] using hstep
    simpa only [Equiv.symm_apply_apply] using unfoldChain h
  · intro h
    induction h with
    | zero => exact MoveChain.zero
    | succ _ hs ih => exact MoveChain.succ ih ((mapped_move_iff e L hsub hnorm _ _ _).mpr hs)

private theorem mapped_rebuilt_iff (n : ℕ) (U : Set (LBall d)) (B Q : LBall d) :
    IsRebuilt n (mapBall e '' U) (mapBall e B) (mapBall e Q) ↔ IsRebuilt n U B Q := by
  have hinj : Function.Injective (mapLabel e) := by
    intro β γ h
    cases β
    cases γ
    simpa only [mapLabel, Label.mk.injEq, e.injective.eq_iff] using h
  unfold IsRebuilt
  change (mapLabel e Q.label = mapLabel e B.label ∧
    ¬ eBall (e B.center) ((1 + muStage d n / 4) * B.radius) ⊆ _ ∧
    (∃ k, MoveChain _ (mapTrial e (firstTrial n B)) k (mapTrial e (Q.center, Q.radius))) ∧
    IsRetainedTrial _ (mapTrial e (Q.center, Q.radius))) ↔ _
  simp only [hinj.eq_iff, mapped_subset_iff e L hsub hnorm, mapped_retained_iff e L hsub hnorm,
    mapped_chain_iff e L hsub hnorm, LBall.ball, LBall.dilate]

private theorem rebuildPhase_map (n N : ℕ) (top prev : Set (LBall d)) :
    rebuildPhase n N (mapBall e '' top) (mapBall e '' prev) =
      mapBall e '' rebuildPhase n N top prev := by
  have hsteps (k : ℕ) : rebuildSteps n N (mapBall e '' top) (mapBall e '' prev) k =
      mapBall e '' rebuildSteps n N top prev k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [rebuildSteps.eq_2, rebuildSteps.eq_2, image_union, ih]
      congr 1
      ext Q
      obtain ⟨Q, rfl⟩ := (mapLBall e).surjective Q
      change mapLBall e Q ∈ _ ↔ mapLBall e Q ∈ mapLBall e '' _
      rw [(mapLBall e).injective.mem_set_image]
      simp only [mem_ofPred_eq, exists_mem_image]
      change (∃ B ∈ prev, k < N ∧ B.label.generation = N - (k + 1) ∧
        IsRebuilt n (mapBall e '' rebuildSteps n N top prev k) (mapBall e B) (mapBall e Q)) ↔ _
      simp only [mapped_rebuilt_iff e L hsub hnorm]
  exact hsteps N

omit hsub hnorm in
private theorem generation_image (f : PDE.Vec d → PDE.Vec d) (H : Set (Label d)) (n : ℕ) :
    {β ∈ mapLabel f '' H | β.generation = n} =
      mapLabel f '' {β ∈ H | β.generation = n} := by
  ext β
  constructor
  · rintro ⟨⟨γ, hγ, rfl⟩, hg⟩
    exact ⟨γ, ⟨hγ, hg⟩, rfl⟩
  · rintro ⟨γ, ⟨hγ, hg⟩, rfl⟩
    exact ⟨⟨γ, hγ, rfl⟩, hg⟩

omit hsub hnorm in
private theorem newTop_map (n : ℕ) (H : Set (Label d)) (c : ℝ) :
    newTop n (mapLabel e '' H) c = mapBall e '' newTop n H c := by
  unfold newTop
  rw [generation_image, image_image, image_image]
  rfl

omit hsub hnorm in
private theorem dilateTop_map (n : ℕ) (U : Set (LBall d)) :
    dilateTop n (mapBall e '' U) = mapBall e '' dilateTop n U := by
  have hgen : {B ∈ mapBall e '' U | B.label.generation = n} =
      mapBall e '' {B ∈ U | B.label.generation = n} := by
    ext B
    constructor
    · rintro ⟨⟨Q, hQ, rfl⟩, hg⟩
      exact ⟨Q, ⟨hQ, hg⟩, rfl⟩
    · rintro ⟨Q, ⟨hQ, hg⟩, rfl⟩
      exact ⟨⟨Q, hQ, rfl⟩, hg⟩
  unfold dilateTop
  rw [hgen, image_image, image_image]
  rfl

private theorem enlargementPhases_map (n : ℕ) (H : Set (Label d)) (W : Set (LBall d))
    (i : Fin 8) :
    enlargementPhases n (mapLabel e '' H) (mapBall e '' W) i =
      mapBall e '' enlargementPhases n H W i := by
  unfold enlargementPhases
  simp only [newTop_map, dilateTop_map, rebuildPhase_map e L hsub hnorm]
  fin_cases i <;> rfl

theorem wBalls_map_homeomorph (n : ℕ) (H : Set (Label d)) (i : Fin 8) :
    wBalls n (mapLabel e '' H) i = mapBall e '' wBalls n H i := by
  have hremoved (k : ℕ) : removedBalls (mapLabel e '' H) k = mapBall e '' removedBalls H k := by
    induction k with
    | zero => simp only [removedBalls, image_empty]
    | succ k ih => rw [removedBalls, removedBalls, ih, enlargementPhases_map e L hsub hnorm]
  rw [wBalls, wBalls, hremoved, enlargementPhases_map e L hsub hnorm]

end

end IsotropicDrift.Construction

end
