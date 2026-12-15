/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Enlargement.Lifetime
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Proofs.Enlargement.Trials
import IsotropicDrift.Proofs.Enlargement.Contacts
import Mathlib.Tactic.Linarith

/-!
# Descending induction within a rebuilding phase

At a generation, the induction supplies the bounds of the higher balls and
the buffers that keep all old triggers in the new higher union. Terminal
trials then give the buffer and history for the generation under construction.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem finite_ballsMeeting_of_bounds {H : Set (Label d)} {W : Set (LBall d)}
    {Rcap : ℝ} (hfin : ∀ E : Set (Vec d), Bornology.IsBounded E →
      {β ∈ H | β.center ∈ E}.Finite)
    (hinj : InjOn LBall.label W) (hb : ∀ C ∈ W, EnlargementBallBounds H C)
    (hcap : ∀ β ∈ H, 1.51 * cAttach d * β.radius ≤ Rcap)
    (p : Vec d) (r : ℝ) : (ballsMeeting (eBall p r) W).Finite := by
  apply Finite.of_finite_image (f := LBall.label) _
    (hinj.mono (fun _ hc => hc.1))
  refine (hfin (Metric.ball p (2 * Rcap + r)) Metric.isBounded_ball).subset ?_
  rintro _ ⟨C, ⟨hC, x, hxC, hxp⟩, rfl⟩
  have hB := hb C hC
  have hur := hB.radius_upper.trans (hcap _ hB.label_mem)
  have htri := vecEuclideanNorm_add_le (C.label.center - C.center) (C.center - x)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm C.label.center C.center,
    vecEuclideanNorm_sub_comm C.center x] at htri
  have htri' := vecEuclideanNorm_add_le (C.label.center - x) (x - p)
  rw [sub_add_sub_cancel] at htri'
  change vecEuclideanNorm (x - C.center) < C.radius at hxC
  change vecEuclideanNorm (x - p) < r at hxp
  refine ⟨hB.label_mem, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_vecEuclideanNorm _).trans_lt (by
    linarith only [htri, htri', hxC, hxp, hB.center_bound, hur])

private theorem enlargement_gen_trials {H : Set (Label d)} {n N : ℕ}
    {top prev : Set (LBall d)} {B : LBall d} {F : ℝ} {l : ℕ} {Rcap : ℝ}
    (hd : 3 ≤ d) (hF : 1 ≤ F) (hF' : F ≤ 1.0001)
    (htop : ∀ C ∈ top, C.label.generation = N)
    (hH : ∀ β ∈ H, 0 < (β : Label d).radius)
    (hfin : ∀ E : Set (Vec d), Bornology.IsBounded E → {β ∈ H | β.center ∈ E}.Finite)
    (hcap : ∀ β ∈ H, 1.51 * cAttach d * β.radius ≤ Rcap)
    (hgap : ∀ A C : LBall d, EnlargementBallBounds H A → EnlargementBallBounds H C →
      A.label.generation < C.label.generation → A.radius ≤ enlargementRadiusRatio d * C.radius)
    (hsep : ∀ A C : LBall d, EnlargementBallBounds H A → EnlargementBallBounds H C →
      A.label ≠ C.label → A.label.generation = C.label.generation →
      2 * (A.radius + C.radius) ≤ vecEuclideanNorm (A.center - C.center))
    (hβ : B.label ∈ H)
    (h0 : EnlargementHistory H B.label F
      {C ∈ rebuildPhase n N top prev | B.label.generation < C.label.generation} l (firstTrial n B))
    (hinj : InjOn LBall.label (rebuildPhase n N top prev))
    (hupper : ∀ C ∈ {C ∈ rebuildPhase n N top prev | B.label.generation < C.label.generation},
      EnlargementBallBounds H C) :
    ∀ k q, MoveChain {C ∈ rebuildPhase n N top prev | B.label.generation < C.label.generation}
      (firstTrial n B) k q →
      EnlargementHistory H B.label F
        {C ∈ rebuildPhase n N top prev | B.label.generation < C.label.generation} (l + k) q ∧
      (¬ eBall q.1 q.2 ⊆ ballsUnion
          {C ∈ rebuildPhase n N top prev | B.label.generation < C.label.generation} →
        ¬ IsRetainedTrial {C ∈ rebuildPhase n N top prev | B.label.generation < C.label.generation} q →
        ∃! q', MoveStep {C ∈ rebuildPhase n N top prev | B.label.generation < C.label.generation} q q') := by
  let U := {C ∈ rebuildPhase n N top prev | B.label.generation < C.label.generation}
  have hinjU : InjOn LBall.label U := hinj.mono (fun _ h => h.1)
  have hSize (q : Vec d × ℝ) (h : EnlargementBallBounds H (⟨B.label, q.1, q.2⟩ : LBall d))
      (C : LBall d) (hc : EnlargementBallBounds H C) (hg : B.label.generation < C.label.generation) :
      q.2 ≤ enlargementRadiusRatio d * C.radius := hgap _ _ h hc hg
  have hScale (q : Vec d × ℝ) (h : EnlargementBallBounds H (⟨B.label, q.1, q.2⟩ : LBall d)) :
      ∀ C ∈ U, 0 < C.radius ∧ q.2 ≤ enlargementRadiusRatio d * C.radius := by
    intro C hC
    have hC' := hupper C hC
    exact ⟨(mul_pos (by norm_num) (hH _ hC'.label_mem)).trans_le hC'.radius_lower,
      hSize q h C hC' hC.2⟩
  have hSep : ∀ A ∈ U, ∀ C ∈ U, A ≠ C → A.label.generation = C.label.generation →
      2 * (A.radius + C.radius) ≤ vecEuclideanNorm (A.center - C.center) := by
    intro A hA C hC hne hgen
    exact hsep A C (hupper A hA) (hupper C hC) (fun he => hne (hinjU hA hC he)) hgen
  have hMeet (q : Vec d × ℝ) : (ballsMeeting (eBall q.1 (10 * Real.sqrt d * q.2)) U).Finite :=
    finite_ballsMeeting_of_bounds hfin hinjU hupper hcap _ _
  have hNorm (k) (q) (hq : MoveChain U (firstTrial n B) k q) :
      EnlargementHistory H B.label F U (l + k) q := by
    induction hq with
    | zero => exact h0
    | @succ k p q _ hs ih =>
      have hb := ih.bounds hd hF' hβ (hH _ hβ)
      exact ih.move hd hF hF' hs
        (enlargement_contact_pairwise htop (hScale p hb) hSep)
        (fun C hC => ⟨hupper C hC, hC.2⟩) (hSize p hb) hH (hMeet p)
  intro k q hq
  have hq' := hNorm k q hq
  refine ⟨hq', fun hn hr => ?_⟩
  have hb := hq'.bounds hd hF' hβ (hH _ hβ)
  have hContact : (contactBalls U q).Finite := (hMeet q).subset fun C hC => by
    obtain ⟨z, ⟨hzC, _⟩, hz⟩ := hC.2
    -- If the sphere meets an open window, the ball also meets that window.
    change z ∈ frontier (eBall C.center C.radius) at hzC
    rw [(enlargement_isOpen_eBall C.center C.radius).frontier_eq] at hzC
    obtain ⟨y, hy⟩ := mem_closure_iff_nhds'.1 hzC.1 _
      ((enlargement_isOpen_eBall _ _).mem_nhds hz)
    exact ⟨hC.1, y, y.property, hy⟩
  exact moveStep_existsUnique_of_phase htop (hScale q hb) hSep hContact hn hr

/-- The outcomes obtained together in one phase of the rebuilding induction. -/
structure EnlargementPhaseFacts (H : Set (Label d)) (F : ℝ) (n N : ℕ)
    (prev W : Set (LBall d)) : Prop where
  history : ∀ C ∈ W, ∃ k, EnlargementHistory H C.label F
    {A ∈ W | C.label.generation < A.label.generation} k (C.center, C.radius)
  progress : ∀ B ∈ prev, B.label.generation < N →
    ∀ k q, MoveChain {C ∈ W | B.label.generation < C.label.generation} (firstTrial n B) k q →
      (k ≤ jAttach d ∧ q.2 ≤ 1.51 * cAttach d * B.label.radius ∧
        vecEuclideanNorm (q.1 - B.label.center) < q.2) ∧
      (¬ eBall q.1 q.2 ⊆ ballsUnion {C ∈ W | B.label.generation < C.label.generation} →
        ¬ IsRetainedTrial {C ∈ W | B.label.generation < C.label.generation} q →
        ∃! q', MoveStep {C ∈ W | B.label.generation < C.label.generation} q q')
  buffer : ∀ B ∈ prev, (B.dilate (1 + muStage d n / 4)).ball ⊆
    ballsUnion {C ∈ W | B.label.generation ≤ C.label.generation}

/-- Descending induction on the generation of the ball being rebuilt. -/
theorem enlargement_phase_induction {H : Set (Label d)} {n N : ℕ}
    {top prev : Set (LBall d)} {F : ℝ} {Rcap : ℝ}
    (hd : 3 ≤ d) (hF : 1 ≤ F) (hF' : F * (1 + muStage d n) ≤ 1.0001)
    (htop : ∀ C ∈ top, C.label.generation = N)
    (hH : ∀ β ∈ H, 0 < (β : Label d).radius)
    (hfin : ∀ E : Set (Vec d), Bornology.IsBounded E → {β ∈ H | β.center ∈ E}.Finite)
    (hcap : ∀ β ∈ H, 1.51 * cAttach d * β.radius ≤ Rcap)
    (hgap : ∀ A C : LBall d, EnlargementBallBounds H A → EnlargementBallBounds H C →
      A.label.generation < C.label.generation → A.radius ≤ enlargementRadiusRatio d * C.radius)
    (hsep : ∀ A C : LBall d, EnlargementBallBounds H A → EnlargementBallBounds H C →
      A.label ≠ C.label → A.label.generation = C.label.generation →
      2 * (A.radius + C.radius) ≤ vecEuclideanNorm (A.center - C.center))
    (hinj : InjOn LBall.label (rebuildPhase n N top prev))
    (hpLabel : ∀ B ∈ prev, B.label ∈ H)
    (hLabel : ∀ C ∈ rebuildPhase n N top prev, C.label ∈ H)
    (hpGen : ∀ B ∈ prev, B.label.generation ≤ N)
    (hpHist : ∀ B ∈ prev, ∃ k, EnlargementHistory H B.label F
      {A ∈ prev | B.label.generation < A.label.generation} k (B.center, B.radius))
    (htHist : ∀ C ∈ top, ∃ k, EnlargementHistory H C.label (F * (1 + muStage d n))
      {A ∈ rebuildPhase n N top prev | C.label.generation < A.label.generation} k (C.center, C.radius))
    (htBuffer : ∀ B ∈ prev, B.label.generation = N →
      (B.dilate (1 + muStage d n / 4)).ball ⊆ ballsUnion top) :
    EnlargementPhaseFacts H (F * (1 + muStage d n)) n N prev (rebuildPhase n N top prev) := by
  let W := rebuildPhase n N top prev
  let f := 1 + muStage d n
  have hf : 1 ≤ f := by dsimp only [f]; linarith only [muStage_nonneg d n]
  have hfF : 1 ≤ F * f := one_le_mul_of_one_le_of_one_le hF hf
  have hWgen : ∀ C ∈ W, C.label.generation ≤ N := by
    intro C hC
    change C ∈ rebuildPhase n N top prev at hC
    rw [rebuildPhase_eq _ _ _ _ htop] at hC
    rcases hC with ht | ⟨B, _, hB, hreb⟩
    · exact (htop C ht).le
    · rw [hreb.1]; exact hB.le
  have hRank (j : ℕ) (hj : j ≤ N) :
      (∀ C ∈ W, C.label.generation = j → ∃ k, EnlargementHistory H C.label (F * f)
        {A ∈ W | j < A.label.generation} k (C.center, C.radius)) ∧
      ∀ B ∈ prev, B.label.generation = j →
        ((j < N) → ∀ k q, MoveChain {C ∈ W | j < C.label.generation} (firstTrial n B) k q →
          (k ≤ jAttach d ∧ q.2 ≤ 1.51 * cAttach d * B.label.radius ∧
            vecEuclideanNorm (q.1 - B.label.center) < q.2) ∧
          (¬ eBall q.1 q.2 ⊆ ballsUnion {C ∈ W | j < C.label.generation} →
            ¬ IsRetainedTrial {C ∈ W | j < C.label.generation} q →
            ∃! q', MoveStep {C ∈ W | j < C.label.generation} q q')) ∧
        (B.dilate (1 + muStage d n / 4)).ball ⊆ ballsUnion {C ∈ W | j ≤ C.label.generation} := by
    induction hm : N - j using Nat.strong_induction_on generalizing j with
    | h m ih =>
      let U := {C ∈ W | j < C.label.generation}
      let V := {C ∈ prev | j < C.label.generation}
      have hSub : ballsUnion V ⊆ ballsUnion U := by
        intro x hx
        obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.mp hx
        have hbuf := (ih (N - A.label.generation) (by have := hA.2; have := hpGen A hA.1; omega) _ (hpGen A hA.1) rfl).2
          A hA.1 rfl |>.2
        obtain ⟨l, hAh⟩ := hpHist A hA.1
        have hbase : A.ball ⊆ (A.dilate (1 + muStage d n / 4)).ball := by
          intro y hy
          have hp := hAh.radius_pos
          have hμ := mul_nonneg (div_nonneg (muStage_nonneg d n) (by norm_num : 0 ≤ (4 : ℝ))) hp.le
          change vecEuclideanNorm (y - A.center) < (1 + muStage d n / 4) * A.radius
          change vecEuclideanNorm (y - A.center) < A.radius at hy
          linarith only [hy, hμ]
        exact (iUnion₂_mono' fun C hC => ⟨C, ⟨hC.1, hA.2.trans_le hC.2⟩, subset_rfl⟩)
          (hbuf (hbase hxA))
      have hUpper : ∀ C ∈ U, EnlargementBallBounds H C := by
        intro C hC
        have hg := hC.2
        obtain ⟨k, hk⟩ := (ih (N - C.label.generation) (by have := hWgen C hC.1; omega)
          _ (hWgen C hC.1) rfl).1 C hC.1 rfl
        exact hk.bounds hd hF' (hLabel C hC.1) (hH _ (hLabel C hC.1))
      have hTrials (B : LBall d) (hB : B ∈ prev) (hgen : B.label.generation = j) :
          ∃ l, ∀ k q, MoveChain U (firstTrial n B) k q →
            EnlargementHistory H B.label (F * f) U (l + k) q ∧
            (¬ eBall q.1 q.2 ⊆ ballsUnion U → ¬ IsRetainedTrial U q → ∃! q', MoveStep U q q') := by
        obtain ⟨l, hl⟩ := hpHist B hB
        have h0 := hl
        rw [hgen] at h0
        have hdil := h0.dilate hf hSub
        have hb : B.label ∈ H := hpLabel B hB
        refine ⟨l, ?_⟩
        have he : {C ∈ rebuildPhase n N top prev | B.label.generation < C.label.generation} = U := by
          rw [hgen]
        have h0' : EnlargementHistory H B.label (F * f) U l (firstTrial n B) := hdil
        rw [← he] at h0' hUpper ⊢
        exact enlargement_gen_trials hd hfF hF' htop hH hfin hcap hgap hsep hb h0' hinj hUpper
      constructor
      · intro C hC hgen
        change C ∈ rebuildPhase n N top prev at hC
        rw [rebuildPhase_eq _ _ _ _ htop] at hC
        rcases hC with ht | ⟨B, hB, _, hreb⟩
        · simpa only [hgen] using htHist C ht
        · have he := hreb.1
          have hgen' : B.label.generation = j := he.symm ▸ hgen
          obtain ⟨k, hk⟩ := hreb.2.2.1
          rw [hgen'] at hk
          obtain ⟨l, hl⟩ := hTrials B hB hgen'
          exact ⟨l + k, he ▸ (hl k _ hk).1⟩
      intro B hB hgen
      obtain ⟨l, hl⟩ := hTrials B hB hgen
      have hProgress (k q) (hk : MoveChain U (firstTrial n B) k q) :
          (k ≤ jAttach d ∧ q.2 ≤ 1.51 * cAttach d * B.label.radius ∧
            vecEuclideanNorm (q.1 - B.label.center) < q.2) ∧
          (¬ eBall q.1 q.2 ⊆ ballsUnion U → ¬ IsRetainedTrial U q → ∃! q', MoveStep U q q') := by
        obtain ⟨hh, hp⟩ := hl k q hk
        have hb := hpLabel B hB
        exact ⟨⟨(Nat.le_add_left k l).trans (hh.moves_le hd), (hh.bounds hd hF' hb (hH _ hb)).radius_upper,
          hh.center_bound⟩, hp⟩
      refine ⟨fun _ => hProgress, ?_⟩
      have hUsub : ballsUnion U ⊆ ballsUnion {C ∈ W | j ≤ C.label.generation} :=
        iUnion₂_mono' fun C hC => ⟨C, ⟨hC.1, hC.2.le⟩, subset_rfl⟩
      rcases hj.lt_or_eq with hlt | rfl
      · by_cases hskip : (B.dilate (1 + muStage d n / 4)).ball ⊆ ballsUnion U
        · exact hskip.trans hUsub
        have hterm := terminal_existsUnique_of_progress (firstTrial n B) (jAttach d)
          (fun k q hk => (hProgress k q hk).1.1)
          (fun k q hk hn hr => (hProgress k q hk).2 hn hr |>.exists)
        obtain ⟨q, ⟨⟨k, hk⟩, ht⟩⟩ := hterm.exists
        have hR := (hl 0 _ MoveChain.zero).1.radius_pos
        have hbr : 0 ≤ B.radius := by
          obtain ⟨a, ha⟩ := hpHist B hB
          exact ha.radius_pos.le
        have hdil : (B.dilate (1 + muStage d n / 4)).ball ⊆ (eBall (firstTrial n B).1 (firstTrial n B).2) := by
          intro x hx
          have hμ := muStage_nonneg d n
          have hcoef : 1 + muStage d n / 4 ≤ 1 + muStage d n := by linarith only [hμ]
          exact (show vecEuclideanNorm (x - B.center) < _ from hx).trans_le
            (mul_le_mul_of_nonneg_right hcoef hbr)
        refine hdil.trans ((moveChain_ball_subset hk hR.le).trans ?_)
        rcases ht with ht | ht
        · exact ht.trans hUsub
        · let C : LBall d := ⟨B.label, q.1, q.2⟩
          have hc : C ∈ W := by
            change C ∈ rebuildPhase n N top prev
            rw [rebuildPhase_eq _ _ _ _ htop]
            refine Or.inr ⟨B, hB, hgen ▸ hlt, rfl, ?_⟩
            rw [hgen]
            exact ⟨hskip, ⟨k, hk⟩, ht⟩
          exact subset_biUnion_of_mem (u := LBall.ball) (show C ∈ {C ∈ W | j ≤ C.label.generation}
            from ⟨hc, hgen.ge⟩)
      · refine (htBuffer B hB hgen).trans (iUnion₂_mono' fun C hc => ?_)
        refine ⟨C, ⟨?_, (htop C hc).ge⟩, subset_rfl⟩
        change C ∈ rebuildPhase n j top prev
        rw [rebuildPhase_eq _ _ _ _ htop]
        exact Or.inl hc
  exact ⟨fun C hC => (hRank _ (hWgen C hC)).1 C hC rfl,
    fun B hB hlt => ((hRank _ (hpGen B hB)).2 B hB rfl).1 hlt,
    fun B hB => ((hRank _ (hpGen B hB)).2 B hB rfl).2⟩

end IsotropicDrift.Construction

end
