/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Sweep.PairFacts

/-!
# Clause (i) of `d.attached` and separation for the balls of an increasing pair

The balls of `𝒲_i`, with their labels replaced by the ball itself (`nominalList` of the labels
of `U`), still satisfy Definition `d.attached`(i) (Section 7, p.enlargement(a), Section 7);
balls of one generation are so far apart that their doubles are disjoint (`l.hierarchy`(a),
Section 8).
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem ballsUnion_image {f : LBall d → LBall d} (hc : ∀ C, (f C).center = C.center)
    (hr : ∀ C, (f C).radius = C.radius) (P : Set (LBall d)) :
    ballsUnion (f '' P) = ballsUnion P := by
  unfold ballsUnion
  ext x
  simp only [mem_iUnion, exists_prop, mem_image]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, hx⟩
    exact ⟨C, hC, by simpa only [LBall.ball, hc, hr] using hx⟩
  · rintro ⟨C, hC, hx⟩
    exact ⟨f C, ⟨C, hC, rfl⟩, by simpa only [LBall.ball, hc, hr] using hx⟩

private theorem higherUnion_image {f : LBall d → LBall d} (hc : ∀ C, (f C).center = C.center)
    (hr : ∀ C, (f C).radius = C.radius) (hg : ∀ C, (f C).label.generation = C.label.generation)
    (W : Set (LBall d)) (k : ℕ) : higherUnion (f '' W) k = higherUnion W k := by
  unfold higherUnion
  have : {B ∈ f '' W | k < B.label.generation} = f '' {B ∈ W | k < B.label.generation} := by
    ext B
    constructor
    · rintro ⟨⟨C, hC, rfl⟩, hk⟩
      exact ⟨C, ⟨hC, by simpa only [hg] using hk⟩, rfl⟩
    · rintro ⟨C, ⟨hC, hk⟩, rfl⟩
      exact ⟨⟨C, hC, rfl⟩, by simpa only [hg] using hk⟩
  rw [this, ballsUnion_image hc hr]

/-- Clause (i) of `d.attached` is stable under changing the labels of the balls, provided the
centers, radii and generations are kept. -/
theorem attachedClauseI_image {ϑ : ℝ} {W : Set (LBall d)} (f : LBall d → LBall d)
    (hc : ∀ C, (f C).center = C.center) (hr : ∀ C, (f C).radius = C.radius)
    (hg : ∀ C, (f C).label.generation = C.label.generation) (h : AttachedClauseI ϑ W) :
    AttachedClauseI ϑ (f '' W) := by
  rintro _ ⟨C, hC, rfl⟩
  rcases h C hC with hroot | ⟨P, u, hP⟩
  · left
    unfold IsRootBall at hroot ⊢
    rw [higherUnion_image hc hr hg, hc, hr, hg]
    exact hroot
  · right
    refine ⟨f '' P, u, ?_⟩
    obtain ⟨hne, hPW, hu, hset, hj⟩ := hP
    refine ⟨hne.image f, ?_, hu, ?_, ?_⟩
    · rintro _ ⟨Q, hQ, rfl⟩
      exact ⟨⟨Q, (hPW Q hQ).1, rfl⟩, by rw [hg, hg]; exact (hPW Q hQ).2⟩
    · rw [higherUnion_image hc hr hg, ballsUnion_image hc hr, hc, hr, hg]
      exact hset
    · rintro _ ⟨Q, hQ, rfl⟩
      simp only [hc, hr, LBall.ball]
      exact hj Q hQ

/-- Clause (3): the nominal list of the labels of a family of balls satisfying
`d.attached`(i) satisfies it. -/
theorem attachedClauseI_nominalList {ϑ : ℝ} {W : Set (LBall d)} (h : AttachedClauseI ϑ W) :
    AttachedClauseI ϑ (nominalList (LBall.toLabel '' W)) := by
  have : nominalList (LBall.toLabel '' W) =
      (fun C : LBall d => (⟨C.toLabel, C.center, C.radius⟩ : LBall d)) '' W := by
    unfold nominalList
    rw [image_image]
    rfl
  rw [this]
  exact attachedClauseI_image _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h

/-- Clause (5): the doubles of two distinct balls of one generation in `𝒲_i` are disjoint. -/
theorem sweepPair_disjoint {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hF : SweepPairFacts S n H) (i : Fin 8) {β γ : Label d}
    (hβ : β ∈ LBall.toLabel '' wBalls n H i) (hγ : γ ∈ LBall.toLabel '' wBalls n H i)
    (hne : β ≠ γ) (hgen : β.generation = γ.generation) :
    Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius)) := by
  obtain ⟨A, hA, rfl⟩ := hβ
  obtain ⟨C, hC, rfl⟩ := hγ
  have hlab : A.label ≠ C.label := fun h => hne (by rw [(hF.attached i).1.1 hA hC h])
  have hsep := hF.separated A C (hF.bounds i A hA) (hF.bounds i C hC) hlab hgen
  have hrA := hF.radius_pos i A hA
  have hrC := hF.radius_pos i C hC
  rw [Set.disjoint_left]
  intro x hxA hxC
  have hxA' : PDE.vecEuclideanNorm (x - A.center) < 2 * A.radius := hxA
  have hxC' : PDE.vecEuclideanNorm (x - C.center) < 2 * C.radius := hxC
  have htri : PDE.vecEuclideanNorm (A.center - C.center) ≤
      PDE.vecEuclideanNorm (x - A.center) + PDE.vecEuclideanNorm (x - C.center) := by
    have h1 := PDE.vecEuclideanNorm_add_le (A.center - x) (x - C.center)
    rw [sub_add_sub_cancel, PDE.vecEuclideanNorm_sub_comm A.center x] at h1
    exact h1
  linarith only [hsep, htri, hxA', hxC', hrA, hrC]

end IsotropicDrift.Construction

end
