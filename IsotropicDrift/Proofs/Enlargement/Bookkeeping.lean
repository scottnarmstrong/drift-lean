/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Proofs.Enlargement.Trials
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Tactic.Linarith

/-!
# Phase membership and transfer of the truncated buffers
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem rebuildPhase_top_subset (n N : ℕ) (top prev : Set (LBall d))
    (htop : ∀ B ∈ top, B.label.generation = N) :
    top ⊆ rebuildPhase n N top prev := by
  rw [rebuildPhase_eq n N top prev htop]
  exact subset_union_left

private theorem rebuildPhase_forall {n N : ℕ} {top prev : Set (LBall d)}
    (htop : ∀ B ∈ top, B.label.generation = N) {P : LBall d → Prop}
    (hPtop : ∀ B ∈ top, P B)
    (hPrev : ∀ B ∈ prev, P B)
    (hP : ∀ B B', P B → B.label.generation < N →
        IsRebuilt n {C ∈ rebuildPhase n N top prev | B.label.generation < C.label.generation} B B' →
        P B') :
    ∀ B ∈ rebuildPhase n N top prev, P B := by
  intro Q hQ
  rw [rebuildPhase_eq n N top prev htop] at hQ
  rcases hQ with hQ | ⟨B, hB, hgen, hre⟩
  · exact hPtop _ hQ
  · exact hP _ _ (hPrev B hB) hgen hre

private theorem dilateTop_generation {n : ℕ} {prev : Set (LBall d)} :
    ∀ B ∈ dilateTop n prev, B.label.generation = n := by
  rintro _ ⟨B, ⟨_, hg⟩, rfl⟩
  exact hg

private theorem newTop_generation {n : ℕ} {H : Set (Label d)} {c : ℝ} :
    ∀ B ∈ newTop n H c, B.label.generation = n + 1 := by
  rintro _ ⟨β, ⟨_, hg⟩, rfl⟩
  exact hg

private theorem wBalls_succ_lt_five (n : ℕ) (H : Set (Label d)) (i : Fin 7)
    (hi : (i : ℕ) < 5) :
    wBalls n H i.succ =
      rebuildPhase n n (dilateTop n (wBalls n H i.castSucc)) (wBalls n H i.castSucc) := by
  fin_cases i <;> first | rfl | norm_num at hi

private theorem wBalls_six (n : ℕ) (H : Set (Label d)) :
    wBalls n H 6 = rebuildPhase n (n + 1) (newTop n H 1.10) (wBalls n H 5) := rfl

private theorem wBalls_seven (n : ℕ) (H : Set (Label d)) :
    wBalls n H 7 = rebuildPhase n (n + 1) (newTop n H 1.50) (wBalls n H 6) := rfl

private theorem rebuildPhase_generation_le {n N : ℕ} {top prev : Set (LBall d)}
    (htop : ∀ B ∈ top, B.label.generation = N) :
    ∀ B ∈ rebuildPhase n N top prev, B.label.generation ≤ N := by
  intro B hB
  rw [rebuildPhase_eq _ _ _ _ htop] at hB
  rcases hB with h | ⟨Q, _, hk, hQ⟩
  · exact (htop B h).le
  · exact (hQ.1 ▸ hk).le

private theorem wBalls_prev_generation_le {n : ℕ} {H : Set (Label d)} (i : Fin 7)
    (B : LBall d) (hB : B ∈ wBalls n H i.castSucc) :
    B.label.generation ≤ phaseTopGen n i := by
  fin_cases i
  · change B ∈ removedBalls H n at hB
    change B.label.generation ≤ n
    cases n with
    | zero => exact (notMem_empty B hB).elim
    | succ n =>
      exact rebuildPhase_generation_le newTop_generation B hB
  · exact rebuildPhase_generation_le dilateTop_generation B hB
  · exact rebuildPhase_generation_le dilateTop_generation B hB
  · exact rebuildPhase_generation_le dilateTop_generation B hB
  · exact rebuildPhase_generation_le dilateTop_generation B hB
  · exact (rebuildPhase_generation_le dilateTop_generation B hB).trans (Nat.le_succ n)
  · exact rebuildPhase_generation_le newTop_generation B hB

theorem wBalls_label_mem_radius_lower {H : Set (Label d)} (hH : ∀ β ∈ H, 0 < β.radius) :
    ∀ (n : ℕ) (i : Fin 8) (B : LBall d), B ∈ wBalls n H i →
      B.label ∈ H ∧ 1.10 * B.label.radius ≤ B.radius ∧
        vecEuclideanNorm (B.center - B.label.center) < B.radius := by
  have hP (n N : ℕ) (top prev : Set (LBall d))
      (htop : ∀ B ∈ top, B.label.generation = N)
      (hprev : ∀ B ∈ prev, B.label ∈ H ∧ 1.10 * B.label.radius ≤ B.radius ∧
        vecEuclideanNorm (B.center - B.label.center) < B.radius)
      (ht : ∀ B ∈ top, B.label ∈ H ∧ 1.10 * B.label.radius ≤ B.radius ∧
        vecEuclideanNorm (B.center - B.label.center) < B.radius) :
      ∀ B ∈ rebuildPhase n N top prev, B.label ∈ H ∧ 1.10 * B.label.radius ≤ B.radius ∧
        vecEuclideanNorm (B.center - B.label.center) < B.radius := by
    refine rebuildPhase_forall htop ht hprev fun B Q hB _ hreb => ?_
    have hfac : 1 ≤ 1 + muStage d n := by linarith only [muStage_nonneg d n]
    have hdist := hB.2.2
    have hpos := (vecEuclideanNorm_nonneg _).trans_lt hdist
    have hBtilt : B.radius ≤ (firstTrial n B).2 := by
      change B.radius ≤ (1 + muStage d n) * B.radius
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac hpos.le
    have htrial : 0 ≤ (firstTrial n B).2 := hpos.le.trans hBtilt
    obtain ⟨k, hk⟩ := hreb.2.2.1
    obtain ⟨_, hr, hd⟩ := moveChain_radius_displacement hk htrial
    change (firstTrial n B).2 ≤ Q.radius at hr
    change vecEuclideanNorm (Q.center - B.center) + (firstTrial n B).2 ≤ Q.radius at hd
    rw [hreb.1]
    refine ⟨hB.1, hB.2.1.trans (hBtilt.trans hr), ?_⟩
    have htri := vecEuclideanNorm_add_le (Q.center - B.center) (B.center - B.label.center)
    rw [sub_add_sub_cancel] at htri
    exact htri.trans_lt ((add_lt_add_right (hdist.trans_le hBtilt) _).trans_le hd)
  have hdil (n : ℕ) (prev : Set (LBall d))
      (hprev : ∀ B ∈ prev, B.label ∈ H ∧ 1.10 * B.label.radius ≤ B.radius ∧
        vecEuclideanNorm (B.center - B.label.center) < B.radius) :
      ∀ B ∈ rebuildPhase n n (dilateTop n prev) prev, B.label ∈ H ∧
        1.10 * B.label.radius ≤ B.radius ∧
        vecEuclideanNorm (B.center - B.label.center) < B.radius := by
    apply hP _ _ _ _ dilateTop_generation hprev
    rintro _ ⟨B, ⟨hB, _⟩, rfl⟩
    obtain ⟨hmem, hrad, hdist⟩ := hprev _ hB
    have hle : B.radius ≤ (1 + muStage d n) * B.radius := by
      have hp := (vecEuclideanNorm_nonneg _).trans_lt hdist
      rw [add_mul, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (muStage_nonneg d n) hp.le)
    exact ⟨hmem, hrad.trans hle, hdist.trans_le hle⟩
  have hnew (n : ℕ) (prev : Set (LBall d)) (c : ℝ) (hc : 1.10 ≤ c)
      (hprev : ∀ B ∈ prev, B.label ∈ H ∧ 1.10 * B.label.radius ≤ B.radius ∧
        vecEuclideanNorm (B.center - B.label.center) < B.radius) :
      ∀ B ∈ rebuildPhase n (n + 1) (newTop n H c) prev, B.label ∈ H ∧
        1.10 * B.label.radius ≤ B.radius ∧
        vecEuclideanNorm (B.center - B.label.center) < B.radius := by
    apply hP _ _ _ _ newTop_generation hprev
    rintro _ ⟨β, ⟨hβ, _⟩, rfl⟩
    change β ∈ H ∧ 1.10 * β.radius ≤ c * β.radius ∧
      vecEuclideanNorm (β.center - β.center) < c * β.radius
    refine ⟨hβ, mul_le_mul_of_nonneg_right hc (hH β hβ).le, ?_⟩
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_pos (by linarith only [hc]) (hH β hβ)
  have hphase (n : ℕ) (h₀ : ∀ B ∈ removedBalls H n, B.label ∈ H ∧
      1.10 * B.label.radius ≤ B.radius ∧
      vecEuclideanNorm (B.center - B.label.center) < B.radius) :
      ∀ i B, B ∈ wBalls n H i → B.label ∈ H ∧ 1.10 * B.label.radius ≤ B.radius ∧
        vecEuclideanNorm (B.center - B.label.center) < B.radius := by
    have h₁ := hdil n _ h₀
    have h₂ := hdil n _ h₁
    have h₃ := hdil n _ h₂
    have h₄ := hdil n _ h₃
    have h₅ := hdil n _ h₄
    have h₆ := hnew n _ 1.10 le_rfl h₅
    have h₇ := hnew n _ 1.50 (by norm_num) h₆
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₇
  have hremoved (n : ℕ) : ∀ B ∈ removedBalls H n, B.label ∈ H ∧
      1.10 * B.label.radius ≤ B.radius ∧
      vecEuclideanNorm (B.center - B.label.center) < B.radius := by
    induction n with
    | zero => exact fun B h => (notMem_empty B h).elim
    | succ n ih => exact hphase n ih 7
  exact fun n => hphase n (hremoved n)

private theorem mem_wBalls_six_top {n : ℕ} {H : Set (Label d)} {B : LBall d}
    (hB : B ∈ wBalls n H 6) (hk : B.label.generation = n + 1) :
    B ∈ newTop n H 1.10 := by
  rw [wBalls_six, rebuildPhase_eq _ _ _ _ newTop_generation] at hB
  rcases hB with hB | ⟨Q, _, hgen, hreb⟩
  · exact hB
  · exact (Nat.lt_irrefl _ (hreb.1 ▸ (hk ▸ hgen))).elim

theorem wBalls_contains_newTop (n : ℕ) (H : Set (Label d)) :
    newTop n H 1.10 ⊆ wBalls n H 6 ∧ newTop n H 1.50 ⊆ wBalls n H 7 :=
  ⟨rebuildPhase_top_subset _ _ _ _ newTop_generation,
    rebuildPhase_top_subset _ _ _ _ newTop_generation⟩

theorem wBalls_buffer_of_terminal {n : ℕ} {H : Set (Label d)}
    (hH : ∀ β ∈ H, 0 < β.radius) (i : Fin 7)
    (hterm : ∀ B ∈ wBalls n H i.castSucc, B.label.generation < phaseTopGen n i →
      ¬ (B.dilate (1 + muStage d n / 4)).ball ⊆
        ballsUnion {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation} →
      ∃ q : Vec d × ℝ,
        (∃ k, MoveChain {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation}
          (firstTrial n B) k q) ∧
        (eBall q.1 q.2 ⊆
          ballsUnion {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation} ∨
          IsRetainedTrial {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation} q)) :
    ∀ j, ∀ B ∈ wBalls n H i.castSucc, j ≤ B.label.generation →
      (B.dilate (1 + muStage d n / 4)).ball ⊆
        ballsUnion {C ∈ wBalls n H i.succ | j ≤ C.label.generation} := by
  intro j B hB hj
  have hμ := muStage_nonneg d n
  have hrad := le_of_lt (wBalls_label_mem_radius_lower hH n i.castSucc B hB).2.2
  have hBr : 0 ≤ B.radius := (vecEuclideanNorm_nonneg _).trans hrad
  have hmul : (1 + muStage d n / 4) * B.radius ≤ (1 + muStage d n) * B.radius :=
    mul_le_mul_of_nonneg_right (by linarith only [hμ]) hBr
  have hsub : (B.dilate (1 + muStage d n / 4)).ball ⊆ eBall (firstTrial n B).1 (firstTrial n B).2 :=
    fun x hx => (show vecEuclideanNorm (x - B.center) < _ from hx).trans_le hmul
  have htopsub : ∀ Q ∈ wBalls n H i.succ, j ≤ Q.label.generation →
      Q.ball ⊆ ballsUnion {C ∈ wBalls n H i.succ | j ≤ C.label.generation} := fun Q hQ hgen =>
    subset_biUnion_of_mem (u := LBall.ball) ⟨hQ, hgen⟩
  let U := {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation}
  have hUp : ballsUnion U ⊆ ballsUnion {C ∈ wBalls n H i.succ | j ≤ C.label.generation} := by
    apply iUnion₂_mono'
    exact fun Q hQ => ⟨Q, ⟨hQ.1, hj.trans hQ.2.le⟩, subset_rfl⟩
  rcases lt_or_eq_of_le (wBalls_prev_generation_le i B hB) with hlt | heq
  · by_cases hcontained : (B.dilate (1 + muStage d n / 4)).ball ⊆ ballsUnion U
    · exact hcontained.trans hUp
    obtain ⟨q, ⟨k, hk⟩, ho | hr⟩ := hterm B hB hlt hcontained
    · exact hsub.trans ((moveChain_ball_subset hk (mul_nonneg (by linarith only [hμ]) hBr)).trans
        (ho.trans hUp))
    · let Q : LBall d := ⟨B.label, q.1, q.2⟩
      have hreb : IsRebuilt n U B Q := ⟨rfl, hcontained, ⟨k, hk⟩, hr⟩
      have hQ : Q ∈ wBalls n H i.succ := by
        have hQ' : Q ∈ {Q' | ∃ B' ∈ wBalls n H i.castSucc,
            B'.label.generation < phaseTopGen n i ∧
              IsRebuilt n {C ∈ wBalls n H i.succ | B'.label.generation < C.label.generation} B' Q'} :=
          ⟨B, hB, hlt, hreb⟩
        have hmem (top : Set (LBall d))
            (ht : ∀ B' ∈ top, B'.label.generation = phaseTopGen n i)
            (he : wBalls n H i.succ = rebuildPhase n (phaseTopGen n i) top
              (wBalls n H i.castSucc)) : Q ∈ wBalls n H i.succ := by
          rw [he] at hQ' ⊢
          rw [rebuildPhase_eq _ _ _ _ ht]
          exact Or.inr hQ'
        by_cases hi : (i : ℕ) < 5
        · exact hmem (dilateTop n (wBalls n H i.castSucc))
            (by simpa only [phaseTopGen, ite_eq_left hi] using dilateTop_generation)
            (by simpa only [phaseTopGen, ite_eq_left hi] using wBalls_succ_lt_five n H i hi)
        · fin_cases i <;> first | (exfalso; exact hi (by decide)) |
            exact hmem (newTop n H 1.10) newTop_generation (wBalls_six n H) |
            exact hmem (newTop n H 1.50) newTop_generation (wBalls_seven n H)
      exact hsub.trans ((moveChain_ball_subset hk (mul_nonneg (by linarith only [hμ]) hBr)).trans
        (htopsub Q hQ hj))
  · by_cases hi : (i : ℕ) < 5
    · let Q := B.dilate (1 + muStage d n)
      have hgen : B.label.generation = n := by simpa only [phaseTopGen, ite_eq_left hi] using heq
      have hQ : Q ∈ wBalls n H i.succ := by
        rw [wBalls_succ_lt_five n H i hi]
        exact rebuildPhase_top_subset _ _ _ _ dilateTop_generation ⟨B, ⟨hB, hgen⟩, rfl⟩
      exact hsub.trans (htopsub Q hQ hj)
    · have hi6 : i = 6 := by
        fin_cases i <;> first | rfl | (exfalso; exact hi (by decide)) |
          have hle := rebuildPhase_generation_le (n := n) (N := n) dilateTop_generation B hB
          change B.label.generation = n + 1 at heq
          omega
      subst i
      have hbtop := mem_wBalls_six_top hB heq
      obtain ⟨β, ⟨hβ, hgen⟩, hBeq⟩ := hbtop
      subst B
      let Q : LBall d := ⟨β, β.center, 1.50 * β.radius⟩
      have hQ : Q ∈ wBalls n H 7 := (wBalls_contains_newTop n H).2 ⟨β, ⟨hβ, hgen⟩, rfl⟩
      intro x hx
      apply htopsub Q hQ hj
      change vecEuclideanNorm (x - β.center) < 1.50 * β.radius
      change vecEuclideanNorm (x - β.center) < (1 + muStage d n / 4) * (1.10 * β.radius) at hx
      have hfac : (1 + muStage d n / 4) * 1.10 ≤ 1.50 := by
        linarith only [muStage_le_one d n]
      rw [← mul_assoc] at hx
      exact hx.trans_le (mul_le_mul_of_nonneg_right hfac (hH β hβ).le)

theorem wSet_open (n : ℕ) (H : Set (Label d)) (i : Fin 8) : IsOpen (wSet n H i) := by
  apply isOpen_iUnion
  intro B
  apply isOpen_iUnion
  intro _
  exact isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

theorem wSet_zero (n : ℕ) (H : Set (Label d)) :
    wSet n H 0 = ballsUnion (removedBalls H n) := rfl

theorem wSet_seven (n : ℕ) (H : Set (Label d)) :
    wSet n H 7 = ballsUnion (removedBalls H (n + 1)) := rfl

end IsotropicDrift.Construction

end
