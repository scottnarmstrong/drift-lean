/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Enlargement.Stages
import IsotropicDrift.Proofs.Hierarchy.Separation
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import Mathlib.Tactic.Linarith

/-!
# Uniform hierarchy bounds for the enlargement induction
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

theorem enlargement_cAttach_one_le (d : ℕ) : 1 ≤ cAttach d :=
  one_le_pow₀ (by linarith only [mAttach_ge_two d])

private theorem enlargement_one_le_cRad (d : ℕ) : 1 ≤ cRad d := by
  unfold cRad
  have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [hp]

theorem enlargement_bounds_rescaled {H : Set (Label d)} {W : Set (LBall d)}
    (hH : ∀ b ∈ H, 0 < (b : Label d).radius)
    (hi : InjOn LBall.label W)
    (hb : ∀ C ∈ W, EnlargementBallBounds H C) :
    IsRescaledList H (2 * cRad d * cAttach d) W := by
  refine ⟨hi, fun C hC => ?_⟩
  have hB := hb C hC
  have hβ := hH _ hB.label_mem
  have hcoef : 1.51 * cAttach d ≤ 2 * cRad d * cAttach d := by
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (enlargement_cAttach_one_le d))
    linarith only [enlargement_one_le_cRad d]
  have hup := hB.radius_upper.trans (mul_le_mul_of_nonneg_right hcoef hβ.le)
  exact ⟨hB.label_mem, (le_mul_of_one_le_left hβ.le (by norm_num)).trans hB.radius_lower,
    hup, hB.center_bound.le.trans hup⟩

private theorem pair_label_injOn {B C : LBall d} (hne : B.label ≠ C.label) :
    InjOn LBall.label ({B, C} : Set (LBall d)) := by
  intro A hA A' hA' he
  simp only [mem_insert_iff, mem_singleton_iff] at hA hA'
  rcases hA with rfl | rfl <;> rcases hA' with rfl | rfl
  · rfl
  · exact (hne he).elim
  · exact (hne he.symm).elim
  · rfl

theorem enlargement_label_radius_le {S : ScaleParameters K α} {N : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S N H) {β : Label d} (hβ : β ∈ H) :
    β.radius ≤ S.r N := by
  have hτ := hierarchy_tau_pos (K := K) S.one_lt_alpha
  have hβpos := (hH.1.1 β hβ).1
  have hgen := (hH.1.1 β hβ).2.2
  have hf := Real.rpow_le_one_of_one_le_of_nonpos
    (hierarchy_radius_one_le S (β.generation - 1))
    (show -(2.25 * K.tau α) ≤ 0 by linarith only [hτ])
  calc
    _ ≤ cRad d * β.radius := le_mul_of_one_le_left hβpos.le (enlargement_one_le_cRad d)
    _ ≤ _ := (hH.2.2.1 _ hβ).2
    _ ≤ S.r β.generation := mul_le_of_le_one_left (hierarchy_radius_pos S _).le hf
    _ ≤ S.r N := hierarchy_radius_mono S hgen

/-- By taking the base exponent large, the hierarchy's ratio bound can be
made smaller than any prescribed positive dimensional constant. -/
theorem enlargement_gHole_threshold (hα : 1 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → gHole S ≤ ε := by
  let C := 2 * cRad d * cAttach d / ε
  have hcRad : 0 < cRad d := zero_lt_one.trans_le (enlargement_one_le_cRad d)
  have hcAttach : 0 < cAttach d := zero_lt_one.trans_le (enlargement_cAttach_one_le d)
  have hC : 0 < C := by dsimp [C]; positivity
  have hτ := hierarchy_tau_pos (K := K) hα
  obtain ⟨N, hN⟩ := hierarchy_scale_threshold (K := K) hα C hC (K.tau α / 4) (by positivity)
  refine ⟨N, fun S hS => ?_⟩
  have hb := hN S hS 0
  unfold gHole gammaStar
  rw [show -(K.tau α) / 4 = -(K.tau α / 4) by ring,
    Real.rpow_neg (hierarchy_radius_pos S _).le, ← div_eq_mul_inv]
  have hp := Real.rpow_pos_of_pos (hierarchy_radius_pos S 0) (K.tau α / 4)
  exact (div_le_iff₀ hp).2 (by linarith only [(div_le_iff₀ hε).1 hb])

/-- The stage induction at admissible hierarchy scales. The separation
threshold is also chosen to give the same-generation gap used for components. -/
theorem enlargement_stage_threshold (hd : 3 ≤ d)
    (hSep : 100000002 * (2 * cRad d * cAttach d) ≤ K.rSep) (hα : 1 < α) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S (n + 1) H →
        (∀ (m : ℕ) (i : Fin 7), EnlargementPhaseFacts H (enlargementDilationBudget d m i.succ.val)
          m (phaseTopGen m i) (wBalls m H i.castSucc) (wBalls m H i.succ)) ∧
        (∀ (i : Fin 8), ∀ B ∈ wBalls n H i, ∃ k,
          EnlargementHistory H B.label (enlargementDilationBudget d n i.val)
            {A ∈ wBalls n H i | B.label.generation < A.label.generation} k (B.center, B.radius)) ∧
        (∀ A C : LBall d, EnlargementBallBounds H A → EnlargementBallBounds H C →
          (A.label.generation < C.label.generation → A.radius ≤ gHole S * C.radius) ∧
          (A.label ≠ C.label → A.label.generation = C.label.generation →
            100000000 * (A.radius + C.radius) ≤ vecEuclideanNorm (A.center - C.center))) ∧
        gHole S ≤ enlargementRadiusRatio d := by
  let A₀ := 2 * cRad d * cAttach d
  have hA₀ : 1 ≤ A₀ := by
    have h := mul_le_mul (show (1 : ℝ) ≤ 2 * cRad d by
      linarith only [enlargement_one_le_cRad d]) (enlargement_cAttach_one_le d)
        zero_le_one (by linarith only [enlargement_one_le_cRad d])
    simpa only [one_mul] using h
  have hK : A₀ ≤ K.rSep := (le_mul_of_one_le_left (zero_le_one.trans hA₀)
    (by norm_num : (1 : ℝ) ≤ 100000002)).trans hSep
  obtain ⟨Ns, hs⟩ := hierarchy_separation_threshold (α := α) hd hK
  obtain ⟨Ng, hg⟩ := enlargement_gHole_threshold (K := K) hα (enlargementRadiusRatio_pos d)
  refine ⟨max Ns Ng, fun S hSN n H hH => ?_⟩
  have hg' := hg S ((le_max_right _ _).trans hSN)
  have hHpos : ∀ β ∈ H, 0 < β.radius := fun β hβ => (hH.1.1 _ hβ).1
  have hCompare (B C : LBall d) (hB : EnlargementBallBounds H B) (hC : EnlargementBallBounds H C)
      (hne : B.label ≠ C.label) :
      (B.label.generation < C.label.generation → B.radius ≤ gHole S * C.radius) ∧
      (B.label.generation = C.label.generation →
        100000000 * (B.radius + C.radius) ≤ vecEuclideanNorm (B.center - C.center)) := by
    have hList := enlargement_bounds_rescaled hHpos (pair_label_injOn hne) (by
      intro D hD
      rcases (show D = B ∨ D = C by simpa only [mem_insert_iff, mem_singleton_iff] using hD)
        with rfl | rfl
      · exact hB
      · exact hC)
    have hBmem : B ∈ ({B, C} : Set (LBall d)) := mem_insert _ _
    have hCmem : C ∈ ({B, C} : Set (LBall d)) := mem_insert_of_mem _ (mem_singleton _)
    obtain ⟨hGap, hFar⟩ := hs S ((le_max_left _ _).trans hSN) (n + 1) H hH A₀ hA₀ le_rfl _ hList
    refine ⟨hGap B hBmem C hCmem, fun he => ?_⟩
    have hcoef : 100000002 ≤ K.rSep / A₀ := (le_div_iff₀ (zero_lt_one.trans_le hA₀)).2 hSep
    have hposB := (mul_pos (by norm_num) (hHpos _ hB.label_mem)).trans_le hB.radius_lower
    have hposC := (mul_pos (by norm_num) (hHpos _ hC.label_mem)).trans_le hC.radius_lower
    exact (mul_le_mul_of_nonneg_right (show (100000000 : ℝ) ≤ K.rSep / A₀ - 1 by
      linarith only [hcoef]) (add_nonneg hposB.le hposC.le)).trans (hFar B hBmem C hCmem hne he)
  have hcap : ∀ β ∈ H, 1.51 * cAttach d * β.radius ≤ 1.51 * cAttach d * S.r (n + 1) :=
    fun β hβ => mul_le_mul_of_nonneg_left (enlargement_label_radius_le hH hβ)
      (mul_nonneg (by norm_num) (zero_le_one.trans (enlargement_cAttach_one_le d)))
  have hP := enlargement_stage_induction hd hH.1 hcap
    (fun B C hB hC hlt => ((hCompare B C hB hC
      (fun he => (Nat.ne_of_lt hlt) (congrArg Label.generation he))).1 hlt).trans
        (mul_le_mul_of_nonneg_right hg'
          ((mul_pos (by norm_num) (hHpos _ hC.label_mem)).trans_le hC.radius_lower).le))
    (fun B C hB hC hne heq =>
      (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 100000000 by norm_num)
        (add_nonneg ((mul_pos (by norm_num) (hHpos _ hB.label_mem)).trans_le hB.radius_lower).le
          ((mul_pos (by norm_num) (hHpos _ hC.label_mem)).trans_le hC.radius_lower).le)).trans
          ((hCompare B C hB hC hne).2 heq))
  refine ⟨hP, ?_,
    fun B C hB hC => ⟨fun hlt => (hCompare B C hB hC
      (fun he => (Nat.ne_of_lt hlt) (congrArg Label.generation he))).1 hlt,
      fun hne => (hCompare B C hB hC hne).2⟩, hg'⟩
  intro i
  refine Fin.cases ?_ (fun j => (hP n j).history) i
  cases n with
  | zero => exact fun B hb => (notMem_empty _ hb).elim
  | succ n =>
    have hlast := (hP n (6 : Fin 7)).history
    change ∀ C ∈ wBalls n H 7, ∃ k,
      EnlargementHistory H C.label (enlargementDilationBudget d n 7)
        {B ∈ wBalls n H 7 | C.label.generation < B.label.generation} k (C.center, C.radius) at hlast
    have he : enlargementDilationBudget d n 7 = enlargementDilationBudget d (n + 1) 0 := by
      simp only [enlargementDilationBudget, Finset.prod_range_succ, mul_pow, pow_zero, mul_one]
    rw [he] at hlast
    exact hlast

/-- Bounds for every earlier phase obtained from the same stage induction. -/
theorem enlargement_wBalls_bounds {N : ℕ} {H : Set (Label d)} (hd : 3 ≤ d) (hH : IsHierarchy N H)
    (hs : ∀ m (i : Fin 7), EnlargementPhaseFacts H (enlargementDilationBudget d m i.succ.val)
      m (phaseTopGen m i) (wBalls m H i.castSucc) (wBalls m H i.succ)) :
    ∀ m (i : Fin 8), ∀ C ∈ wBalls m H i, EnlargementBallBounds H C := by
  have hsucc (m : ℕ) (i : Fin 7) (C : LBall d) (hc : C ∈ wBalls m H i.succ) :
      EnlargementBallBounds H C := by
    obtain ⟨k, hk⟩ := (hs m i).history C hc
    have hmem := (wBalls_label_mem_radius_lower (fun β hβ => (hH.1 β hβ).1) m i.succ C hc).1
    exact hk.bounds hd (enlargementDilationBudget_le hd (Nat.le_of_lt_succ i.succ.isLt))
      hmem (hH.1 _ hmem).1
  refine fun m i => Fin.cases ?_ (hsucc m) i
  cases m with
  | zero => exact fun C hc => (notMem_empty C hc).elim
  | succ m => exact hsucc m 6

end IsotropicDrift.Construction

end
