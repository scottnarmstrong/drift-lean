/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift.Construction.GeometryInterface

/-!
# Sanity checks of the geometry (proved; edge cases of the geometry)

The empty list retains nothing, one member retains one ball, a single label has a hole, the
removed set has no ball for generations below `9`, the merge of the empty and of a single ball, and
the empty hierarchy is admissible at every stage.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The empty list has no retained ball. -/
example (t : ℝ) : retained t (∅ : Set (LBall d)) = ∅ := by
  have h : ∀ n k, insertionSteps t (∅ : Set (LBall d)) n k = ∅ := by
    intro n k
    induction k with
    | zero => rfl
    | succ k ih => simp [insertionSteps, ih]
  ext Q
  simp [retained, insertionFrom, h]

/-- A one-member list with a nonempty ball retains `B_{tρ}(z)` with no parents (case (ii)): the
insertion relation is satisfiable and fixed obstacles are not all empty. -/
private theorem mem_retained_singleton (t : ℝ) (c : LBall d) (h : 0 < t * c.radius) :
    (⟨c.dilate t, ∅⟩ : Retained d) ∈ retained t {c} := by
  refine ⟨c.label.generation, by simp, ?_⟩
  have h1 : (⟨c.dilate t, ∅⟩ : Retained d) ∈ insertionSteps t {c} c.label.generation 1 := by
    refine Or.inr ⟨Nat.zero_le _, c, rfl, by simp, rfl, ?_, Or.inl ⟨?_, rfl⟩⟩
    · intro hsub
      have hc : c.center ∈ eBall c.center (t * c.radius) := by
        simpa [eBall, PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot] using h
      simpa [insertionSteps, ballsUnion] using hsub hc
    · simp [insertionSteps, ballsUnion]
  have mono : ∀ k, insertionSteps t {c} c.label.generation 1 ⊆
      insertionSteps t {c} c.label.generation (k + 1) := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => exact ih.trans Set.subset_union_left
  exact mono _ h1

/-- A single label with positive nominal radius has a hole: the holes, their components and
their roots are not vacuous. -/
example (β : Label d) (hβ : 0 < β.radius) :
    (holeSet ({β} : Set (Label d))).Nonempty := by
  set c : LBall d := ⟨β, β.center, 1.2 * (cRad d * β.radius)⟩ with hc
  have hlist : holeList ({β} : Set (Label d)) = {c} := by simp [holeList, hc]
  have hrad : 0 < 2.50 * c.radius := by
    have h1 : 0 < cRad d := by unfold cRad; positivity
    have h2 : 0 < c.radius := mul_pos (by norm_num) (mul_pos h1 hβ)
    exact mul_pos (by norm_num) h2
  have hlab : ∀ n k, ∀ Q ∈ insertionSteps 2.50 {c} n k, Q.ball.label = c.label := by
    intro n k
    induction k with
    | zero => exact fun Q hQ => absurd hQ (Set.notMem_empty Q)
    | succ k ih =>
      rintro Q (hQ | ⟨_, c', hc', _, hout⟩)
      · exact ih Q hQ
      · rw [Set.mem_singleton_iff] at hc'
        exact hc' ▸ hout.1
  have hmem : c.dilate 2.50 ∈ obstacleBalls 2.50 {c} :=
    ⟨_, mem_retained_singleton 2.50 c hrad, rfl⟩
  have hroot : IsRootBall (obstacleBalls 2.50 {c}) (c.dilate 2.50) := by
    have hempty : higherUnion (obstacleBalls 2.50 {c}) β.generation = ∅ := by
      have : {B ∈ obstacleBalls 2.50 {c} | β.generation < B.label.generation} = ∅ := by
        ext B
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨Q, ⟨n, _, hQ⟩, rfl⟩
        rw [hlab n _ Q hQ]
        exact lt_irrefl _
      simp [higherUnion, this, ballsUnion]
    change eBall _ _ ∩ higherUnion _ β.generation = ∅
    rw [hempty, Set.inter_empty]
  have hsub : (c.dilate 2.50).ball ⊆ ballsUnion (obstacleBalls 2.50 {c}) :=
    Set.subset_biUnion_of_mem (u := LBall.ball) hmem
  have hcen : c.center ∈ (c.dilate 2.50).ball := by
    simpa [LBall.ball, LBall.dilate, eBall, PDE.vecEuclideanNorm, PDE.vecNormSq,
      PDE.vecDot] using hrad
  have hconn : IsPreconnected (c.dilate 2.50).ball := by
    refine isPreconnected_of_forall c.center fun y hy => ?_
    refine ⟨segment ℝ c.center y, ?_, left_mem_segment _ _ _, right_mem_segment _ _ _,
      (convex_segment _ _).isPreconnected⟩
    rw [segment_eq_image']
    rintro _ ⟨s, hs, rfl⟩
    have hy' : PDE.vecEuclideanNorm (y - c.center) < 2.50 * c.radius := hy
    change PDE.vecEuclideanNorm (c.center + s • (y - c.center) - c.center) < 2.50 * c.radius
    rw [add_sub_cancel_left]
    refine lt_of_le_of_lt ?_ hy'
    unfold PDE.vecEuclideanNorm
    refine Real.sqrt_le_sqrt ?_
    rw [PDE.vecNormSq_smul]
    exact mul_le_of_le_one_left (PDE.vecNormSq_nonneg _) (pow_le_one₀ hs.1 hs.2)
  refine ⟨⟨connectedComponentIn (ballsUnion (obstacleBalls 2.50 {c})) c.center, c.center,
    2.50 * c.radius⟩, ?_⟩
  rw [holeSet, hlist]
  exact ⟨⟨c.center, hsub hcen, rfl⟩, c.dilate 2.50,
    ⟨hmem, hroot, hconn.subset_connectedComponentIn hcen hsub⟩, rfl, rfl⟩

/-- With no labels, `𝒰_n` is empty for every `n`. -/
example (H : Set (Label d)) (hH : ∀ β ∈ H, 9 ≤ β.generation)
    (n : ℕ) (hn : n ≤ 8) : removedBalls H n = ∅ := by
  have hphase : ∀ m N k, rebuildSteps (d := d) m N ∅ ∅ k = ∅ := by
    intro m N k
    induction k with
    | zero => rfl
    | succ k ih => simp [rebuildSteps, ih]
  induction n with
  | zero => rfl
  | succ n ih =>
    have htop : ∀ c : ℝ, newTop n H c = ∅ := by
      intro c
      have : {β ∈ H | β.generation = n + 1} = ∅ := by
        ext β
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hβ
        have := hH β hβ
        omega
      simp [newTop, this]
    have hdil : dilateTop (d := d) n ∅ = ∅ := by simp [dilateTop]
    simp [removedBalls, enlargementPhases, ih (by omega), hdil, htop, rebuildPhase, hphase]

/-- Every top ball `B_{1.50 r̃}(x)` is a ball of `𝒰_{k_β}` (Section 7). -/
example (H : Set (Label d)) (n : ℕ) (β : Label d) (hβ : β ∈ H)
    (hk : β.generation = n + 1) :
    (⟨β, β.center, 1.50 * β.radius⟩ : LBall d) ∈ removedBalls H (n + 1) := by
  have mono : ∀ (top prev : Set (LBall d)) k,
      top ⊆ rebuildSteps n (n + 1) top prev k := by
    intro top prev k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => exact ih.trans Set.subset_union_left
  exact mono _ _ _ ⟨β, ⟨hβ, hk⟩, rfl⟩

/-- Against an empty higher family every trial with `R > 0` is retained. -/
private theorem isRetainedTrial_empty (q : PDE.Vec d × ℝ) (h : 0 < q.2) :
    IsRetainedTrial (∅ : Set (LBall d)) q := by
  refine ⟨fun hsub => ?_, fun B hB => absurd hB.1.1 (Set.notMem_empty B)⟩
  have hc : q.1 ∈ eBall q.1 q.2 := by
    simpa [eBall, PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot] using h
  simpa [ballsUnion] using hsub hc

/-- Against an empty higher family, a ball of positive radius is rebuilt as its dilation by
`1 + μ_n`. -/
example (n : ℕ) (B : LBall d) (h : 0 < B.radius) :
    IsRebuilt n ∅ B (B.dilate (1 + muStage d n)) := by
  have hμ : 0 ≤ muStage d n := by unfold muStage; positivity
  refine ⟨rfl, fun hsub => ?_, ⟨0, MoveChain.zero⟩,
    isRetainedTrial_empty _ (mul_pos (by linarith) h)⟩
  have hc : B.center ∈ (B.dilate (1 + muStage d n / 4)).ball := by
    have : 0 < (1 + muStage d n / 4) * B.radius := mul_pos (by linarith) h
    simpa [LBall.ball, LBall.dilate, eBall, PDE.vecEuclideanNorm, PDE.vecNormSq,
      PDE.vecDot] using this
  simpa [ballsUnion] using hsub hc

/-- A single ball of weight at most the cap is its own merge. -/
example {ι : Type*} (D : ℝ) (W : ℕ) (B : MBall d ι) (hB : B.weight ≤ W) :
    IsBallMerge D W {B} {B} := by
  have hcomp : joinComponent D {B} B = {B} := by
    refine Set.Subset.antisymm (fun B' h => ?_) (Set.singleton_subset_iff.2 .refl)
    induction h with
    | refl => rfl
    | tail _ hstep _ => exact hstep.1
  have hcap : ¬ IsOverCap W ({B} : Set (MBall d ι)) := by
    rintro ⟨s, hs, hW⟩
    have : s ⊆ {B} := fun x hx => Finset.mem_singleton.2 (hs hx)
    have := Finset.sum_le_sum_of_subset (f := MBall.weight) this
    rw [Finset.sum_singleton] at this
    omega
  refine ⟨1, le_rfl, ⟨{B}, ⟨?_, ?_⟩, rfl⟩, Set.pairwise_singleton _ _⟩
  · rintro B' rfl _ hnt
    rw [hcomp] at hnt
    exact absurd hnt Set.not_nontrivial_singleton
  · ext M
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_eq_left, hcomp,
      Set.not_nontrivial_singleton, false_and, or_false, true_and]
    exact ⟨fun h => ⟨hcap, h⟩, fun h => h.2⟩

/-- The merge of the empty list is empty. -/
example {ι : Type*} (D : ℝ) (W : ℕ) :
    IsBallMerge (d := d) (ι := ι) D W ∅ ∅ := by
  refine ⟨1, le_rfl, ⟨∅, ⟨by simp, ?_⟩, rfl⟩, Set.pairwise_empty _⟩
  simp

/-- A single point has the ball of radius zero. -/
example (c : PDE.Vec d) : IsMinEnclosingBall {c} (c, 0) := by
  refine ⟨?_, fun c' r hr => ?_⟩
  · simp [closedEBall, PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot]
  · have h : PDE.vecEuclideanNorm (c - c') ≤ r := hr rfl
    exact (Real.sqrt_nonneg _).trans h

/-- Admissibility holds for the empty hierarchy at every stage. -/
example {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (n : ℕ) : IsAdmissibleHierarchy S n ∅ := by
  simp [IsAdmissibleHierarchy, IsHierarchy]


end IsotropicDrift.Construction
