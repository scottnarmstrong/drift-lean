/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Enlargement.ScaleBounds
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Proofs.Enlargement.TrialLocality
import IsotropicDrift.Proofs.Enlargement.Trials
import IsotropicDrift.Proofs.Enlargement.Contacts
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.Tactic.Linarith

/-!
# Locality within one enlargement phase

With generation radii at least doubling, the distance paid by a dependency
from generation `j` to `k` is bounded by a constant times `r k - r j`.
This difference telescopes along the descending rebuild.
-/

public section

open Set PDE MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

theorem enlargement_radius_double (S : ScaleParameters K α) {j k : ℕ} (hjk : j < k) :
    2 * S.r j ≤ S.r k := by
  simp only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent]
  let a := Scales.exponent (K.tau α) S.mBase (j + 2)
  let b := Scales.exponent (K.tau α) S.mBase (k + 2)
  have hab : a + 1 ≤ b := (Scales.exponent_strictMono (hierarchy_tau_pos S.one_lt_alpha)
    S.one_le_mBase) (Nat.add_lt_add_right hjk 2)
  change 2 * (3 : ℝ) ^ a ≤ (3 : ℝ) ^ b
  calc
    _ ≤ (3 : ℝ) ^ (a + 1) := by
      rw [pow_succ, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hab

private theorem norm_sub_triangle (a b c : Vec d) :
    vecEuclideanNorm (a - c) ≤ vecEuclideanNorm (a - b) + vecEuclideanNorm (b - c) := by
  simpa only [sub_add_sub_cancel] using vecEuclideanNorm_add_le (a - b) (b - c)

/-- A dimensional constant large enough to bound one trial's test window
about its label and the reach of any ball about its label. -/
@[expose] noncomputable def enlargementWindowFactor (d : ℕ) : ℝ :=
  (10 * Real.sqrt d + 3) * (1.51 * cAttach d)

private theorem window_factor_pos (d : ℕ) : 0 < enlargementWindowFactor d := by
  have h := zero_lt_one.trans_le (enlargement_cAttach_one_le d)
  unfold enlargementWindowFactor
  positivity

theorem enlargement_window_threshold (hα : 1 < α) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ β ∈ H, enlargementWindowFactor d * β.radius ≤ (1 / 100) * S.r β.generation := by
  let C := 100 * enlargementWindowFactor d
  have hC : 0 < C := mul_pos (by norm_num) (window_factor_pos d)
  have hτ := hierarchy_tau_pos (K := K) hα
  obtain ⟨N, hN⟩ := hierarchy_scale_threshold (K := K) hα C hC (2.25 * K.tau α) (by positivity)
  refine ⟨N, fun S hS n H hH β hβ => ?_⟩
  let w := S.r (β.generation - 1)
  have hw := hierarchy_radius_pos S (β.generation - 1)
  have hf := hN S hS (β.generation - 1)
  have hp : 0 < w ^ (2.25 * K.tau α) := Real.rpow_pos_of_pos hw _
  have hc : 1 ≤ cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  have hβp := (hH.1.1 _ hβ).1
  have hrad := (le_mul_of_one_le_left hβp.le hc).trans (hH.2.2.1 _ hβ).2
  change β.radius ≤ w ^ (-(2.25 * K.tau α)) * _ at hrad
  rw [Real.rpow_neg hw.le, inv_mul_eq_div, le_div_iff₀ hp] at hrad
  have htmp := mul_le_mul_of_nonneg_left hf hβp.le
  change β.radius * (100 * enlargementWindowFactor d) ≤
    β.radius * (w ^ (2.25 * K.tau α)) at htmp
  linarith only [hrad, htmp]

/-- A ball satisfying the induction bounds lies in the label's window. -/
theorem enlargement_ball_subset_label_window {H : Set (Label d)} {B : LBall d}
    (h : EnlargementBallBounds H B) :
    B.ball ⊆ eBall B.label.center (enlargementWindowFactor d * B.label.radius) := by
  intro x hx
  have ht := norm_sub_triangle x B.center B.label.center
  have hR := (vecEuclideanNorm_nonneg _).trans_lt h.center_bound
  have hN := Real.sqrt_nonneg (d : ℝ)
  have h' := mul_le_mul_of_nonneg_left h.radius_upper (by linarith only [hN] :
    0 ≤ 10 * Real.sqrt d + 3)
  have h'' := mul_nonneg (show 0 ≤ 10 * Real.sqrt d + 1 by linarith only [hN]) hR.le
  change vecEuclideanNorm (x - B.center) < B.radius at hx
  change vecEuclideanNorm (x - B.label.center) < enlargementWindowFactor d * B.label.radius
  unfold enlargementWindowFactor
  linarith only [ht, hx, h.center_bound, h', h'']

private theorem enlargement_trial_windows (hd : 3 ≤ d) {β : Label d}
    {q : Vec d × ℝ} (hr : q.2 ≤ 1.51 * cAttach d * β.radius)
    (hp : vecEuclideanNorm (q.1 - β.center) < q.2) :
    eBall q.1 q.2 ⊆ eBall β.center (enlargementWindowFactor d * β.radius) ∧
    eBall q.1 (10 * Real.sqrt d * q.2) ⊆
      eBall β.center (enlargementWindowFactor d * β.radius) := by
  have hScale : 1 ≤ 10 * Real.sqrt d :=
    by linarith only [mAttach_add_one_le_contactFactor hd, mAttach_ge_two d]
  have hq := (vecEuclideanNorm_nonneg _).trans_lt hp
  have hmul := mul_le_mul_of_nonneg_right hScale hq.le
  suffices h : eBall q.1 (10 * Real.sqrt d * q.2) ⊆
      eBall β.center (enlargementWindowFactor d * β.radius) from
    ⟨fun x hx => h ((show vecEuclideanNorm (x - q.1) < q.2 from hx).trans_le
      (by simpa only [one_mul] using hmul)), h⟩
  intro x hx
  have ht := norm_sub_triangle x q.1 β.center
  have h' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 10 * Real.sqrt d + 3 by linarith only [hScale])
  change vecEuclideanNorm (x - q.1) < 10 * Real.sqrt d * q.2 at hx
  change vecEuclideanNorm (x - β.center) < enlargementWindowFactor d * β.radius
  unfold enlargementWindowFactor
  linarith only [ht, hx, hp, h', hq]

private theorem buffer_in_label_window {H : Set (Label d)} {B : LBall d}
    (h : EnlargementBallBounds H B) (n : ℕ) :
    (B.dilate (1 + muStage d n / 4)).ball ⊆
      eBall B.label.center (enlargementWindowFactor d * B.label.radius) := by
  intro x hx
  have ht := norm_sub_triangle x B.center B.label.center
  have hR := (vecEuclideanNorm_nonneg _).trans_lt h.center_bound
  have hμ := mul_le_mul_of_nonneg_right (muStage_le_one d n) hR.le
  have h' := mul_le_mul_of_nonneg_left h.radius_upper
    (show 0 ≤ 10 * Real.sqrt d + 3 by positivity)
  have h'' := mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hR.le
  change vecEuclideanNorm (x - B.center) < (1 + muStage d n / 4) * B.radius at hx
  change vecEuclideanNorm (x - B.label.center) < enlargementWindowFactor d * B.label.radius
  unfold enlargementWindowFactor
  linarith only [ht, hx, h.center_bound, hμ, h', h'', hR]

/-- Agreement at a given generation propagates to the rebuilt balls once the
previous-phase balls and all relevant higher balls agree. -/
private theorem local_mem_rebuild_of_agreement {n N : ℕ} {H : Set (Label d)}
    {top top' prev prev' : Set (LBall d)} {C : LBall d} {F : ℝ}
    (hd : 3 ≤ d) (ht : ∀ B ∈ top, B.label.generation = N)
    (ht' : ∀ B ∈ top', B.label.generation = N)
    (hs : EnlargementPhaseFacts H F n N prev (rebuildPhase n N top prev))
    (hp : ∀ B ∈ prev, EnlargementBallBounds H B)
    (hTop : C ∈ top → C ∈ top')
    (hPrev : ∀ B ∈ prev, B.label = C.label → B ∈ prev')
    (hHigher :
      ballsMeeting (eBall C.label.center (enlargementWindowFactor d * C.label.radius))
        {A ∈ rebuildPhase n N top prev | C.label.generation < A.label.generation} =
      ballsMeeting (eBall C.label.center (enlargementWindowFactor d * C.label.radius))
        {A ∈ rebuildPhase n N top' prev' | C.label.generation < A.label.generation})
    (hC : C ∈ rebuildPhase n N top prev) :
    C ∈ rebuildPhase n N top' prev' := by
  rw [rebuildPhase_eq _ _ _ _ ht] at hC
  rw [rebuildPhase_eq _ _ _ _ ht']
  rcases hC with hC | ⟨B, hB, hj, hreb⟩
  · exact Or.inl (hTop hC)
  refine Or.inr ⟨B, hPrev B hB hreb.1.symm, hj, ?_⟩
  have he := hreb.1
  rw [he] at hHigher
  refine isRebuilt_of_meeting_eq (enlargement_isOpen_eBall _ _) hHigher
    (buffer_in_label_window (hp B hB) n) ?_ hreb
  intro k q hq
  have h := ((hs.progress B hB hj k q hq).1)
  exact enlargement_trial_windows hd h.2.1 h.2.2

/-- Labels in the window for a trial of generation `j` are covered by the
budget for whichever higher generation `k` produced the ball. -/
private theorem meeting_budget {S : ScaleParameters K α} {H : Set (Label d)}
    {p : Vec d} {β : Label d} {C : LBall d} {B b : ℝ}
    (hC : EnlargementBallBounds H C)
    (hβsize : enlargementWindowFactor d * β.radius ≤ 1 / 100 * S.r β.generation)
    (hCsize : enlargementWindowFactor d * C.label.radius ≤ 1 / 100 * S.r C.label.generation)
    (hgen : β.generation < C.label.generation)
    (hmeet : (C.ball ∩ eBall β.center (enlargementWindowFactor d * β.radius)).Nonempty)
    (hbudget : vecEuclideanNorm (β.center - p) + (B - 1 / 20 * S.r β.generation) ≤ b) :
    vecEuclideanNorm (C.label.center - p) + (B - 1 / 20 * S.r C.label.generation) ≤ b := by
  obtain ⟨x, hxC, hxβ⟩ := hmeet
  have hxC' := enlargement_ball_subset_label_window hC hxC
  have hdist := norm_sub_triangle C.label.center x β.center
  rw [vecEuclideanNorm_sub_comm C.label.center x] at hdist
  have hdist' := norm_sub_triangle C.label.center β.center p
  have h2 := enlargement_radius_double S hgen
  have hpos := hierarchy_radius_pos S β.generation
  change vecEuclideanNorm (x - β.center) < _ at hxβ
  change vecEuclideanNorm (x - C.label.center) < _ at hxC'
  linarith only [hpos, h2, hxC', hxβ, hdist, hdist', hβsize, hCsize, hbudget]

/-- Descending locality induction for a single phase. A fixed budget `B`
loses `r j / 20` at generation `j`. -/
theorem enlargement_local_phase {S : ScaleParameters K α} {H H' : Set (Label d)}
    {n N : ℕ} {top top' prev prev' : Set (LBall d)} {F b B : ℝ} {p : Vec d}
    (hd : 3 ≤ d) (ht : ∀ C ∈ top, C.label.generation = N)
    (ht' : ∀ C ∈ top', C.label.generation = N)
    (hS : EnlargementPhaseFacts H F n N prev (rebuildPhase n N top prev))
    (hS' : EnlargementPhaseFacts H' F n N prev' (rebuildPhase n N top' prev'))
    (hprev : ∀ C ∈ prev, EnlargementBallBounds H C)
    (hprev' : ∀ C ∈ prev', EnlargementBallBounds H' C)
    (hW : ∀ C ∈ rebuildPhase n N top prev, EnlargementBallBounds H C)
    (hW' : ∀ C ∈ rebuildPhase n N top' prev', EnlargementBallBounds H' C)
    (hsize : ∀ β ∈ H, enlargementWindowFactor d * β.radius ≤ 1 / 100 * S.r β.generation)
    (hsize' : ∀ β ∈ H', enlargementWindowFactor d * β.radius ≤ 1 / 100 * S.r β.generation)
    (hTop : ∀ C : LBall d,
      vecEuclideanNorm (C.label.center - p) + (B - 1 / 20 * S.r C.label.generation) ≤ b →
      (C ∈ top ↔ C ∈ top'))
    (hPrev : ∀ C : LBall d,
      vecEuclideanNorm (C.label.center - p) + (B - 1 / 20 * S.r C.label.generation) ≤ b →
      (C ∈ prev ↔ C ∈ prev')) :
    ∀ C : LBall d,
      vecEuclideanNorm (C.label.center - p) + (B - 1 / 20 * S.r C.label.generation) ≤ b →
      (C ∈ rebuildPhase n N top prev ↔ C ∈ rebuildPhase n N top' prev') := by
  let W := rebuildPhase n N top prev
  let W' := rebuildPhase n N top' prev'
  have hGen {T P : Set (LBall d)} (hT : ∀ C ∈ T, C.label.generation = N) :
      ∀ C ∈ rebuildPhase n N T P, C.label.generation ≤ N := by
    intro C hc
    rw [rebuildPhase_eq _ _ _ _ hT] at hc
    rcases hc with hc | ⟨A, _, hA, hreb⟩
    · exact (hT C hc).le
    · exact hreb.1 ▸ hA.le
  intro C hC
  by_cases hCN : C.label.generation ≤ N
  swap
  · exact ⟨fun h => (hCN (hGen ht C h)).elim, fun h => (hCN (hGen ht' C h)).elim⟩
  induction hRank : N - C.label.generation using Nat.strong_induction_on generalizing C with
  | h m ih =>
    let E := eBall C.label.center (enlargementWindowFactor d * C.label.radius)
    have hEq (hCsize : enlargementWindowFactor d * C.label.radius ≤ 1 / 100 * S.r C.label.generation) :
        ballsMeeting E {A ∈ W | C.label.generation < A.label.generation} =
        ballsMeeting E {A ∈ W' | C.label.generation < A.label.generation} := by
      have hA (A : LBall d) (hAW : A ∈ W ∨ A ∈ W') (hg : C.label.generation < A.label.generation)
          (hm : (A.ball ∩ E).Nonempty) : A ∈ W ↔ A ∈ W' := by
        have ha : A.label.generation ≤ N := hAW.elim (hGen ht A) (hGen ht' A)
        have hb : N - A.label.generation < m := by omega
        have hbudget := hAW.elim
          (fun h => meeting_budget (hW A h) hCsize (hsize _ (hW A h).label_mem) hg hm hC)
          (fun h => meeting_budget (hW' A h) hCsize (hsize' _ (hW' A h).label_mem) hg hm hC)
        exact ih _ hb A hbudget ha rfl
      ext A
      constructor
      · rintro ⟨⟨hA₁, hAg⟩, hAm⟩
        exact ⟨⟨(hA A (Or.inl hA₁) hAg hAm).mp hA₁, hAg⟩, hAm⟩
      · rintro ⟨⟨hA₂, hAg⟩, hAm⟩
        exact ⟨⟨(hA A (Or.inr hA₂) hAg hAm).mpr hA₂, hAg⟩, hAm⟩
    constructor
    · intro hc
      refine local_mem_rebuild_of_agreement hd ht ht' hS hprev ((hTop C hC).mp) ?_ ?_ hc
      · intro A hA he
        exact (hPrev A (he.symm ▸ hC)).mp hA
      · exact hEq (hsize _ (hW C hc).label_mem)
    · intro hc
      refine local_mem_rebuild_of_agreement hd ht' ht hS' hprev' ((hTop C hC).mpr) ?_ ?_ hc
      · intro A hA he
        exact (hPrev A (he.symm ▸ hC)).mpr hA
      · exact (hEq (hsize' _ (hW' C hc).label_mem)).symm

end IsotropicDrift.Construction

end
