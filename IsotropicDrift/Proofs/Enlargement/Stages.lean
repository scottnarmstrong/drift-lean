/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Enlargement.PhaseInduction
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.Enlargement.LabelTracking
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Proofs.Enlargement.TrialBounds
import IsotropicDrift.Proofs.Enlargement.Trials
import IsotropicDrift.Proofs.Hierarchy.Separation
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.Tactic.Linarith

/-!
# Induction over stages and phases of the removed set
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem phase_top_generation {n N : ℕ} {top prev : Set (LBall d)}
    (hN : ∀ C ∈ top, C.label.generation = N) :
    ∀ C ∈ rebuildPhase n N top prev, C.label.generation ≤ N := by
  intro C hC
  rw [rebuildPhase_eq _ _ _ _ hN] at hC
  rcases hC with ht | ⟨B, _, hb, hreb⟩
  · exact (hN C ht).le
  · rw [hreb.1]
    exact hb.le

private theorem top_dilate_gen (n : ℕ) (prev : Set (LBall d)) :
    ∀ C ∈ dilateTop n prev, C.label.generation = n := by
  rintro _ ⟨B, ⟨_, hb⟩, rfl⟩
  exact hb

private theorem top_new_gen (n : ℕ) (H : Set (Label d)) (c : ℝ) :
    ∀ C ∈ newTop n H c, C.label.generation = n + 1 := by
  rintro _ ⟨β, ⟨_, hβ⟩, rfl⟩
  exact hβ

theorem enlargement_generation_le (n : ℕ) (H : Set (Label d)) (i : Fin 8) :
    ∀ C ∈ wBalls n H i, C.label.generation ≤ if i.val < 6 then n else n + 1 := by
  fin_cases i
  · change ∀ C ∈ removedBalls H n, C.label.generation ≤ n
    cases n with
    | zero => exact fun C hc => (notMem_empty C hc).elim
    | succ n => exact phase_top_generation (top_new_gen n H 1.50)
  · exact phase_top_generation (top_dilate_gen n _)
  · exact phase_top_generation (top_dilate_gen n _)
  · exact phase_top_generation (top_dilate_gen n _)
  · exact phase_top_generation (top_dilate_gen n _)
  · exact phase_top_generation (top_dilate_gen n _)
  · exact phase_top_generation (top_new_gen n H 1.10)
  · exact phase_top_generation (top_new_gen n H 1.50)

/-- The product of the pure dilation factors through phase `i` of stage `n`. -/
@[expose] noncomputable def enlargementDilationBudget (d n i : ℕ) : ℝ :=
  (∏ k ∈ Finset.range n, (1 + muStage d k)) ^ 7 * (1 + muStage d n) ^ i

private theorem dilation_product_one_le (d n : ℕ) :
    1 ≤ ∏ k ∈ Finset.range n, (1 + muStage d k) := by
  simpa only [Finset.prod_const_one] using
    (Finset.prod_le_prod₀ (s := Finset.range n) (f := fun _ => (1 : ℝ))
      (g := fun k => 1 + muStage d k) (fun _ _ => zero_le_one)
      (fun k _ => by linarith only [muStage_nonneg d k]))

private theorem dilation_budget_one_le (d n i : ℕ) :
    1 ≤ enlargementDilationBudget d n i := by
  have hp (k : ℕ) : 1 ≤ 1 + muStage d k := by linarith only [muStage_nonneg d k]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (dilation_product_one_le d n))
    (one_le_pow₀ (hp n))

private theorem dilation_budget_stage (d n : ℕ) :
    enlargementDilationBudget d n 7 = enlargementDilationBudget d (n + 1) 0 := by
  simp only [enlargementDilationBudget, Finset.prod_range_succ, mul_pow, pow_zero, mul_one]

theorem enlargementDilationBudget_le {d n i : ℕ} (hd : 3 ≤ d) (hi : i ≤ 7) :
    enlargementDilationBudget d n i ≤ 1.0001 := by
  have hp : 1 ≤ 1 + muStage d n := by linarith only [muStage_nonneg d n]
  have hmul : enlargementDilationBudget d n i ≤ enlargementDilationBudget d n 7 := by
    unfold enlargementDilationBudget
    apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hi)
    exact pow_nonneg (zero_le_one.trans (dilation_product_one_le d n)) _
  rw [dilation_budget_stage] at hmul
  exact hmul.trans ((by simpa only [enlargementDilationBudget, pow_zero, mul_one] using
    (phase_dilation_product_lt hd (n + 1)).le) : enlargementDilationBudget d (n + 1) 0 ≤ _)

private theorem dilation_budget_phase (d n : ℕ) (i : Fin 7) :
    enlargementDilationBudget d n i.succ.val =
      enlargementDilationBudget d n i.castSucc.val * (1 + muStage d n) := by
  simp only [enlargementDilationBudget, Fin.val_succ, Fin.val_castSucc, pow_succ, mul_assoc]

private theorem dilate_top_history {H : Set (Label d)} (n : ℕ) {prev : Set (LBall d)}
    (F : ℝ) (hpGen : ∀ B ∈ prev, B.label.generation ≤ n)
    (hpHist : ∀ B ∈ prev, ∃ k, EnlargementHistory H B.label F
      {A ∈ prev | B.label.generation < A.label.generation} k (B.center, B.radius)) :
    ∀ C ∈ dilateTop n prev, ∃ k, EnlargementHistory H C.label (F * (1 + muStage d n))
      {A ∈ rebuildPhase n n (dilateTop n prev) prev | C.label.generation < A.label.generation}
      k (C.center, C.radius) := by
  rintro _ ⟨B, ⟨hB, hgen⟩, rfl⟩
  obtain ⟨k, hk⟩ := hpHist B hB
  refine ⟨k, hk.dilate (by linarith only [muStage_nonneg d n]) ?_⟩
  intro x hx
  obtain ⟨A, hA, _⟩ := mem_iUnion₂.mp hx
  exact ((hpGen A hA.1).not_gt (hgen ▸ hA.2)).elim

private theorem dilate_top_buffer (n : ℕ) {prev : Set (LBall d)}
    (hpos : ∀ B ∈ prev, 0 ≤ B.radius) :
    ∀ B ∈ prev, B.label.generation = n →
      (B.dilate (1 + muStage d n / 4)).ball ⊆ ballsUnion (dilateTop n prev) := by
  intro B hb hg x hx
  refine mem_iUnion₂_of_mem ⟨B, ⟨hb, hg⟩, rfl⟩ ?_
  have hcoef : 1 + muStage d n / 4 ≤ 1 + muStage d n := by
    linarith only [muStage_nonneg d n]
  exact (show vecEuclideanNorm (x - B.center) < _ from hx).trans_le
    (mul_le_mul_of_nonneg_right hcoef (hpos B hb))

private theorem new_top_history {H : Set (Label d)} (n : ℕ) {W : Set (LBall d)} {F c : ℝ}
    (hH : ∀ β ∈ H, 0 < (β : Label d).radius) (hc : 1.10 ≤ c) (hc' : c ≤ 1.50 * F) :
    ∀ C ∈ newTop n H c, ∃ k,
      EnlargementHistory H C.label F {A ∈ W | C.label.generation < A.label.generation}
        k (C.center, C.radius) := by
  rintro _ ⟨β, ⟨hβ, _⟩, rfl⟩
  exact ⟨0, enlargementHistory_birth _ _ _ _ _ (hH _ hβ) hc hc'⟩

private theorem new_top_buffer {H : Set (Label d)} (n : ℕ)
    (hH : ∀ β ∈ H, 0 < (β : Label d).radius) :
    ∀ B ∈ wBalls n H 6, B.label.generation = n + 1 →
      (B.dilate (1 + muStage d n / 4)).ball ⊆ ballsUnion (newTop n H 1.50) := by
  intro B hB hg
  change B ∈ rebuildPhase n (n + 1) (newTop n H 1.10) (wBalls n H 5) at hB
  rw [rebuildPhase_eq _ _ _ _ (top_new_gen n H 1.10)] at hB
  rcases hB with htop | ⟨C, _, hc, hreb⟩
  · obtain ⟨β, ⟨hβ, he⟩, rfl⟩ := htop
    intro x hx
    refine mem_iUnion₂_of_mem ⟨β, ⟨hβ, he⟩, rfl⟩ ?_
    change vecEuclideanNorm (x - β.center) < 1.50 * β.radius
    change vecEuclideanNorm (x - β.center) < (1 + muStage d n / 4) * (1.10 * β.radius) at hx
    have hcoef : (1 + muStage d n / 4) * 1.10 ≤ 1.50 := by
      linarith only [muStage_le_one d n]
    rw [← mul_assoc] at hx
    exact hx.trans_le (mul_le_mul_of_nonneg_right hcoef (hH _ hβ).le)
  · rw [← hreb.1, hg] at hc
    exact (Nat.lt_irrefl _ hc).elim

private theorem enlargement_phase_top_data {H : Set (Label d)} (n : ℕ) (i : Fin 7) (F : ℝ)
    (hF : 1 ≤ F) (hH : ∀ β ∈ H, 0 < (β : Label d).radius)
    (hPrev : ∀ B ∈ wBalls n H i.castSucc, ∃ k, EnlargementHistory H B.label F
      {A ∈ wBalls n H i.castSucc | B.label.generation < A.label.generation} k (B.center, B.radius)) :
    ∃ top : Set (LBall d),
      wBalls n H i.succ = rebuildPhase n (phaseTopGen n i) top (wBalls n H i.castSucc) ∧
      (∀ C ∈ top, C.label.generation = phaseTopGen n i) ∧
      (∀ C ∈ top, ∃ k, EnlargementHistory H C.label (F * (1 + muStage d n))
        {A ∈ wBalls n H i.succ | C.label.generation < A.label.generation} k (C.center, C.radius)) ∧
      ∀ B ∈ wBalls n H i.castSucc, B.label.generation = phaseTopGen n i →
        (B.dilate (1 + muStage d n / 4)).ball ⊆ ballsUnion top := by
  by_cases hi : i.val < 5
  · have hN : phaseTopGen n i = n := ite_eq_left hi
    have he : wBalls n H i.succ = rebuildPhase n n (dilateTop n (wBalls n H i.castSucc))
        (wBalls n H i.castSucc) := by
      fin_cases i <;> first | rfl | exact (False.elim (by revert hi; decide))
    rw [hN]
    refine ⟨_, he, top_dilate_gen n _, ?_, dilate_top_buffer n ?_⟩
    · rw [he]
      refine dilate_top_history n F ?_ hPrev
      intro B hB
      have hb := enlargement_generation_le n H i.castSucc B hB
      have hi' : i.castSucc.val < 6 := by change i.val < 6; omega
      rwa [ite_eq_left hi'] at hb
    · intro B hB
      obtain ⟨k, hk⟩ := hPrev B hB
      exact hk.radius_pos.le
  · have hN : phaseTopGen n i = n + 1 := ite_eq_right hi
    have hFnew : 1 ≤ F * (1 + muStage d n) :=
      one_le_mul_of_one_le_of_one_le hF (by linarith only [muStage_nonneg d n])
    have hFnew' : 1.50 ≤ 1.50 * (F * (1 + muStage d n)) := by linarith only [hFnew]
    rw [hN]
    fin_cases i
    all_goals first | (exact (hi (by decide)).elim) | skip
    · refine ⟨newTop n H 1.10, rfl, top_new_gen n H _, new_top_history n hH le_rfl ?_, ?_⟩
      · linarith only [hFnew']
      · intro B hB hb
        have hc : B.label.generation ≤ n := enlargement_generation_le n H 5 B hB
        omega
    · exact ⟨newTop n H 1.50, rfl, top_new_gen n H _,
        new_top_history n hH (by norm_num) hFnew', new_top_buffer n hH⟩

/-- The stage induction, at a fixed admissible input hierarchy and uniform
separation bounds. All earlier stages use that same label set. -/
theorem enlargement_stage_induction {H : Set (Label d)} {N : ℕ} {Rcap : ℝ}
    (hd : 3 ≤ d) (hH : IsHierarchy N H)
    (hcap : ∀ β ∈ H, 1.51 * cAttach d * β.radius ≤ Rcap)
    (hgap : ∀ A C : LBall d, EnlargementBallBounds H A → EnlargementBallBounds H C →
      A.label.generation < C.label.generation → A.radius ≤ enlargementRadiusRatio d * C.radius)
    (hsep : ∀ A C : LBall d, EnlargementBallBounds H A → EnlargementBallBounds H C →
      A.label ≠ C.label → A.label.generation = C.label.generation →
      2 * (A.radius + C.radius) ≤ vecEuclideanNorm (A.center - C.center)) :
    ∀ (n : ℕ) (i : Fin 7), EnlargementPhaseFacts H (enlargementDilationBudget d n i.succ.val)
      n (phaseTopGen n i) (wBalls n H i.castSucc) (wBalls n H i.succ) := by
  have hPos : ∀ β ∈ H, 0 < β.radius := fun β hβ => (hH.1 β hβ).1
  have hStep (n : ℕ) (i : Fin 7)
      (hPrev : ∀ B ∈ wBalls n H i.castSucc, ∃ k,
        EnlargementHistory H B.label (enlargementDilationBudget d n i.castSucc.val)
          {A ∈ wBalls n H i.castSucc | B.label.generation < A.label.generation} k (B.center, B.radius)) :
      EnlargementPhaseFacts H (enlargementDilationBudget d n i.succ.val)
        n (phaseTopGen n i) (wBalls n H i.castSucc) (wBalls n H i.succ) := by
    let F := enlargementDilationBudget d n i.castSucc.val
    have hF : 1 ≤ F := dilation_budget_one_le _ _ _
    obtain ⟨top, he, hTop, htHist, htBuffer⟩ := enlargement_phase_top_data n i F hF hPos hPrev
    have hLabel (j : Fin 8) (C : LBall d) (hc : C ∈ wBalls n H j) : C.label ∈ H :=
      (wBalls_label_mem_radius_lower hPos n j _ hc).1
    have hPrevGen : ∀ B ∈ wBalls n H i.castSucc, B.label.generation ≤ phaseTopGen n i := by
      intro B hB
      have hb := enlargement_generation_le n H i.castSucc B hB
      by_cases hi : i.val < 5
      · have hi' : i.castSucc.val < 6 := by change i.val < 6; omega
        simpa only [phaseTopGen, ite_eq_left hi, ite_eq_left hi'] using hb
      · simp only [phaseTopGen, ite_eq_right hi]
        split at hb
        · exact hb.trans (Nat.le_succ _)
        · exact hb
    have hf := enlargementDilationBudget_le hd (i := i.succ.val) (n := n) (Nat.le_of_lt_succ i.succ.isLt)
    rw [dilation_budget_phase] at hf ⊢
    have hinj := injOn_label_wBalls H n i.succ
    have hLabel' := hLabel i.succ
    rw [he] at hinj hLabel' htHist ⊢
    exact enlargement_phase_induction hd hF hf hTop hPos hH.2 hcap hgap hsep hinj
      (hLabel i.castSucc) hLabel' hPrevGen hPrev htHist htBuffer
  let P (n : ℕ) (i : Fin 8) := ∀ B ∈ wBalls n H i, ∃ k,
    EnlargementHistory H B.label (enlargementDilationBudget d n i.val)
      {A ∈ wBalls n H i | B.label.generation < A.label.generation} k (B.center, B.radius)
  have hPhase (n : ℕ) (h₀ : P n 0) : ∀ i, P n i :=
    Fin.induction h₀ (fun i hi => (hStep n i hi).history)
  have hStage (n : ℕ) : P n 0 := by
    induction n with
    | zero => exact fun B hb => (notMem_empty B hb).elim
    | succ n ih =>
      have hlast := hPhase n ih 7
      change ∀ B ∈ wBalls n H 7, ∃ k,
        EnlargementHistory H B.label (enlargementDilationBudget d n 7)
          {A ∈ wBalls n H 7 | B.label.generation < A.label.generation} k (B.center, B.radius) at hlast
      rw [dilation_budget_stage] at hlast
      exact hlast
  exact fun n i => hStep n i (hPhase n (hStage n) i.castSucc)

end IsotropicDrift.Construction

end
