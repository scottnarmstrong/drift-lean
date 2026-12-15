/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.KitSweep
import IsotropicDrift.Proofs.Enlargement.Attachment
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.Enlargement.ConstructionTheorems
import IsotropicDrift.Proofs.Enlargement.LabelTracking
import IsotropicDrift.Proofs.Enlargement.ScaleBounds
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Enlargement.Trials
import IsotropicDrift.Proofs.UpdateMeasGeometry.Obstacles

/-!
# The balls of the sweep pair of `l.patch` are nested and locally finite

In `l.patch` the pair of the sweep is `(V, U') = (𝒲_{tr+1}, 𝒲_{tr+2})`, `tr ∈ {0, 2}`
(Section 11).  The phases `𝒲_1 → 𝒲_2` and `𝒲_3 → 𝒲_4` dilate the balls of the top
generation and rebuild the lower ones by trials which contain the original ball
(07-holes, `p.enlargement`).  Hence every ball of `U'` contains a ball of `V`; moreover
`⋃V ⊆ ⋃U'`, and only finitely many balls of `V` have their centre in a bounded set.
-/

public section

open MeasureTheory Set IsotropicDrift.Construction PDE

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ}

/-- Every ball of a phase whose top family dilates the preceding set contains a ball of the
preceding set. -/
theorem rebuildPhase_contains_ball {n N : ℕ} {prev : Set (LBall d)}
    (hpos : ∀ B ∈ prev, 0 < B.radius) :
    ∀ C ∈ rebuildPhase n N (dilateTop n prev) prev, ∃ B ∈ prev,
      eBall B.center B.radius ⊆ eBall C.center C.radius := by
  have hdil : ∀ B ∈ prev,
      eBall B.center B.radius ⊆ eBall B.center ((1 + muStage d n) * B.radius) := by
    intro B hB x hx
    have h : vecEuclideanNorm (x - B.center) < B.radius := hx
    change vecEuclideanNorm (x - B.center) < (1 + muStage d n) * B.radius
    exact h.trans_le (le_mul_of_one_le_left (hpos B hB).le
      (le_add_of_nonneg_right (muStage_nonneg d n)))
  suffices h : ∀ k, ∀ C ∈ rebuildSteps n N (dilateTop n prev) prev k, ∃ B ∈ prev,
      eBall B.center B.radius ⊆ eBall C.center C.radius from h N
  intro k
  induction k with
  | zero =>
      intro C hC
      change C ∈ dilateTop n prev at hC
      obtain ⟨B, hB, rfl⟩ := hC
      exact ⟨B, hB.1, hdil B hB.1⟩
  | succ k ih =>
      intro C hC
      change C ∈ rebuildSteps n N (dilateTop n prev) prev k ∪
        {B' | ∃ B ∈ prev, k < N ∧ B.label.generation = N - (k + 1) ∧
          IsRebuilt n (rebuildSteps n N (dilateTop n prev) prev k) B B'} at hC
      rcases hC with hC | ⟨B, hB, -, -, hR⟩
      · exact ih C hC
      · obtain ⟨-, -, ⟨m, hm⟩, -⟩ := hR
        have h0 : 0 ≤ (firstTrial n B).2 :=
          mul_nonneg (add_nonneg zero_le_one (muStage_nonneg d n)) (hpos B hB).le
        exact ⟨B, hB, (hdil B hB).trans (moveChain_ball_subset hm h0)⟩

/-- Every ball of `𝒲_2` contains a ball of `𝒲_1`, and every ball of `𝒲_4` one of `𝒲_3`. -/
theorem wBalls_contains_ball {H : Set (Label d)} (hH : ∀ β ∈ H, 0 < β.radius) (n : ℕ) {tr : ℕ}
    (htr : tr = 0 ∨ tr = 2) :
    ∀ C ∈ wBalls n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩,
      ∃ B ∈ wBalls n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩,
        0 < B.radius ∧ eBall B.center B.radius ⊆ eBall C.center C.radius := by
  have hpos : ∀ i : Fin 8, ∀ B ∈ wBalls n H i, 0 < B.radius := by
    intro i B hB
    obtain ⟨hl, hr, -⟩ := wBalls_label_mem_radius_lower hH n i B hB
    exact (mul_pos (by norm_num) (hH _ hl)).trans_le hr
  have key : ∀ i j : Fin 8, wBalls n H j =
      rebuildPhase n n (dilateTop n (wBalls n H i)) (wBalls n H i) →
      ∀ C ∈ wBalls n H j, ∃ B ∈ wBalls n H i,
        0 < B.radius ∧ eBall B.center B.radius ⊆ eBall C.center C.radius := by
    intro i j h C hC
    rw [h] at hC
    obtain ⟨B, hB, hsub⟩ := rebuildPhase_contains_ball (hpos i) C hC
    exact ⟨B, hB, hpos i B hB, hsub⟩
  rcases htr with rfl | rfl
  · exact key ⟨1, by decide⟩ ⟨2, by decide⟩ rfl
  · exact key ⟨3, by decide⟩ ⟨4, by decide⟩ rfl

private theorem ballsSet_dilatedBalls (p : ConstructionParams d) (n : ℕ) (H : Set (Label d))
    (i : Fin 8) : ballsSet (dilatedBalls p n H i) = wSet n H i := by
  unfold ballsSet dilatedBalls wSet ballsUnion
  rw [biUnion_image]
  rfl

/-- **The geometry of the sweep pair** of `l.patch`, for all hierarchies at stage `n` (used at
stage `n + 1`): `⋃V ⊆ ⋃U'`, every ball of `U'` contains a ball of `V`, and the balls of `V` with
centre in a bounded set are finite in number. -/
theorem patch_sweep_geometry (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (p : ConstructionParams d) (n : ℕ)
      (H : Set (Label d)), IsAdmissibleHierarchy S n H → ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
      ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩) ⊆
          ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩) ∧
        (∀ β ∈ dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩,
          ∃ γ ∈ dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩,
            0 < γ.radius ∧ eBall γ.center γ.radius ⊆ eBall β.center β.radius) ∧
        ∀ E : Set (Vec d), Bornology.IsBounded E →
          {γ ∈ dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩ |
            γ.center ∈ E ∧ 0 < γ.radius}.Finite := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (enlargement_chain hd)
    (enlargement_attached hd))
  intro K α S ⟨hchain, hatt⟩ p n H hH tr htr
  have hH' : IsAdmissibleHierarchy S (n + 1) H :=
    IsotropicDrift.Proofs.UpdateMeasGeometry.admissibleHierarchy_mono_stage hH (Nat.le_succ n)
  have hrad : ∀ β ∈ H, 0 < β.radius := fun β hβ => (hH'.1.1 β hβ).1
  refine ⟨?_, ?_, ?_⟩
  · rw [ballsSet_dilatedBalls, ballsSet_dilatedBalls]
    have h := (hchain n H hH').2.1
    rcases htr with rfl | rfl
    · exact h ⟨1, by decide⟩
    · exact h ⟨3, by decide⟩
  · rintro β ⟨C, hC, rfl⟩
    obtain ⟨B, hB, hBr, hsub⟩ := wBalls_contains_ball hrad n htr C hC
    exact ⟨B.toLabel, ⟨B, hB, rfl⟩, hBr, hsub⟩
  · intro E hE
    set i : Fin 8 := ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩ with hi
    have hA : 0 ≤ 1.51 * cAttach d := by
      have h : 0 ≤ cAttach d := le_of_lt (lt_of_lt_of_le zero_lt_one
        (enlargement_cAttach_one_le d))
      exact mul_nonneg (by norm_num) h
    have hR : ∀ B ∈ wBalls n H i, B.radius ≤ 1.51 * cAttach d * S.r (n + 1) := by
      intro B hB
      have h := ((hatt n H hH' i).2 B hB).2.1
      have hl := (wBalls_label_mem_radius_lower hrad n i B hB).1
      exact h.trans (mul_le_mul_of_nonneg_left (enlargement_label_radius_le hH' hl) hA)
    have h := finite_wBalls_center_in_of_radius_le hH'.1 hR E hE
    refine (h.image LBall.toLabel).subset ?_
    rintro γ ⟨⟨B, hB, rfl⟩, hc, -⟩
    exact ⟨B, ⟨hB, hc⟩, rfl⟩

end IsotropicDrift.Proofs.UpdateMeasPatch

end
