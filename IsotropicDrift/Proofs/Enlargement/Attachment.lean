/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Enlargement.ScaleBounds
import IsotropicDrift.Proofs.Enlargement.AttachmentGeometry
import IsotropicDrift.Proofs.Enlargement.Components
import IsotropicDrift.Proofs.Enlargement.Contacts
import IsotropicDrift.Proofs.Enlargement.LabelTracking
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Proofs.Enlargement.Trials
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Tactic.Linarith

/-!
# Attached phase families and their roots
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem retained_or_top {n N : ℕ} {top prev : Set (LBall d)}
    (ht : ∀ C ∈ top, C.label.generation = N) {B : LBall d}
    (hB : B ∈ rebuildPhase n N top prev) :
    IsRetainedTrial {C ∈ rebuildPhase n N top prev | B.label.generation < C.label.generation}
      (B.center, B.radius) ∨ IsRootBall (rebuildPhase n N top prev) B := by
  rw [rebuildPhase_eq _ _ _ _ ht] at hB
  rcases hB with hB | ⟨A, _, _, hreb⟩
  · right
    apply eq_empty_iff_forall_notMem.2
    rintro x ⟨_, hx⟩
    obtain ⟨C, hC, _⟩ := mem_iUnion₂.mp hx
    have hgt := hC.2
    rw [ht B hB] at hgt
    have hm := hC.1
    rw [rebuildPhase_eq _ _ _ _ ht] at hm
    rcases hm with hC | ⟨D, _, hlt, hr⟩
    · exact (Nat.lt_irrefl _ (ht C hC ▸ hgt))
    · rw [hr.1] at hgt
      omega
  · left
    simpa only [hreb.1] using hreb.2.2.2

private theorem wBalls_empty_or_rebuild (n : ℕ) (H : Set (Label d)) (i : Fin 8) :
    wBalls n H i = ∅ ∨ ∃ (m N : ℕ) (top prev : Set (LBall d)),
      (∀ C ∈ top, C.label.generation = N) ∧ wBalls n H i = rebuildPhase m N top prev := by
  have hNew (m : ℕ) (c : ℝ) : ∀ C ∈ newTop m H c, C.label.generation = m + 1 := by
    rintro _ ⟨β, ⟨_, hg⟩, rfl⟩
    exact hg
  have hDil (m : ℕ) (prev : Set (LBall d)) : ∀ C ∈ dilateTop m prev, C.label.generation = m := by
    rintro _ ⟨B, ⟨_, hg⟩, rfl⟩
    exact hg
  fin_cases i
  · cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ⟨n, n + 1, newTop n H 1.50, wBalls n H 6, hNew n 1.50, rfl⟩
  · exact Or.inr ⟨n, n, dilateTop n (wBalls n H 0), wBalls n H 0, hDil n _, rfl⟩
  · exact Or.inr ⟨n, n, dilateTop n (wBalls n H 1), wBalls n H 1, hDil n _, rfl⟩
  · exact Or.inr ⟨n, n, dilateTop n (wBalls n H 2), wBalls n H 2, hDil n _, rfl⟩
  · exact Or.inr ⟨n, n, dilateTop n (wBalls n H 3), wBalls n H 3, hDil n _, rfl⟩
  · exact Or.inr ⟨n, n, dilateTop n (wBalls n H 4), wBalls n H 4, hDil n _, rfl⟩
  · exact Or.inr ⟨n, n + 1, newTop n H 1.10, wBalls n H 5, hNew n 1.10, rfl⟩
  · exact Or.inr ⟨n, n + 1, newTop n H 1.50, wBalls n H 6, hNew n 1.50, rfl⟩

private theorem finite_meeting_wBalls {H : Set (Label d)} {N n : ℕ} {i : Fin 8} {Rcap : ℝ}
    (hH : IsHierarchy N H) (hR : ∀ C ∈ wBalls n H i, C.radius ≤ Rcap)
    (p : Vec d) (r : ℝ) :
    (ballsMeeting (eBall p r) (wBalls n H i)).Finite := by
  refine (finite_wBalls_center_in_of_radius_le hH hR (Metric.ball p (Rcap + r))
    Metric.isBounded_ball).subset ?_
  rintro C ⟨hC, x, hxC, hxp⟩
  refine ⟨hC, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  apply (norm_le_vecEuclideanNorm _).trans_lt
  have htri := vecEuclideanNorm_add_le (C.center - x) (x - p)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm C.center x] at htri
  change vecEuclideanNorm (x - C.center) < C.radius at hxC
  change vecEuclideanNorm (x - p) < r at hxp
  linarith only [htri, hxC, hxp, hR C hC]

private theorem wBalls_clauseI {H : Set (Label d)} {n N : ℕ} {i : Fin 8} {Rcap : ℝ}
    (hd : 3 ≤ d) (hH : IsHierarchy N H)
    (hCap : ∀ C ∈ wBalls n H i, C.radius ≤ Rcap)
    (hPos : ∀ C ∈ wBalls n H i, 0 < C.radius)
    (hGap : ∀ A ∈ wBalls n H i, ∀ C ∈ wBalls n H i,
      A.label.generation < C.label.generation → A.radius ≤ enlargementRadiusRatio d * C.radius)
    (hSep : ∀ A ∈ wBalls n H i, ∀ C ∈ wBalls n H i, A ≠ C →
      A.label.generation = C.label.generation →
      2 * (A.radius + C.radius) ≤ vecEuclideanNorm (A.center - C.center)) :
    AttachedClauseI (varthetaD d) (wBalls n H i) := by
  have hFin := finite_meeting_wBalls hH hCap
  rcases wBalls_empty_or_rebuild n H i with he | ⟨m, M, top, prev, ht, he⟩
  · rw [he]
    exact fun B hb => (notMem_empty B hb).elim
  rw [he] at hPos hGap hSep hFin ⊢
  intro B hB
  rcases retained_or_top ht hB with hR | hR
  · let U := {C ∈ rebuildPhase m M top prev | B.label.generation < C.label.generation}
    have hScale : ∀ C ∈ U, 0 < C.radius ∧ B.radius ≤ enlargementRadiusRatio d * C.radius :=
      fun C hC => ⟨hPos C hC.1, hGap B hB C hC.1 hC.2⟩
    exact retained_trial_root_or_attached hd (hPos B hB) hR
      ((hFin _ _).subset (fun C hc => ⟨hc.1.1, hc.2⟩))
      (fun C hc => hScale C hc.1)
      (enlargement_contact_pairwise ht hScale (fun A hA C hC => hSep A hA.1 C hC.1))
  · exact Or.inl hR

private theorem enlargement_root_of_history {H : Set (Label d)} {W : Set (LBall d)}
    {B : LBall d} {F : ℝ} {k : ℕ}
    (h : EnlargementHistory H B.label F {C ∈ W | B.label.generation < C.label.generation}
      k (B.center, B.radius)) (hRoot : IsRootBall W B) (hF : 1 ≤ F) (hF' : F ≤ 1.0001)
    (hB : 0 < B.label.radius) :
    B.center = B.label.center ∧ B.radius ≤ 1.501 * B.label.radius := by
  have hk : k = 0 := by
    by_contra hn
    obtain ⟨C, p₀, hC, _, _⟩ := h.triggers
    let a : Fin k := ⟨0, Nat.pos_of_ne_zero hn⟩
    obtain ⟨_, _, hsub, _, _, hDepth⟩ := hC a
    have hR := h.radius_pos
    change 0 < B.radius at hR
    have hFpos : 0 < mAttach d * F := by
      have hm := mAttach_ge_two d
      have hf := zero_lt_one.trans_le hF
      positivity
    have hDepth' : 0 < (C a).radius - vecEuclideanNorm (B.center - (C a).center) := by
      apply pos_of_mul_pos_right _ hFpos.le
      exact (show 0 < 0.48 * B.radius by positivity).trans_le hDepth
    have hx : B.center ∈ eBall B.center (2.4 * B.radius) ∩ higherUnion W B.label.generation := by
      refine ⟨?_, hsub (sub_pos.mp hDepth')⟩
      change vecEuclideanNorm (B.center - B.center) < _
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      positivity
    rw [hRoot] at hx
    exact notMem_empty _ hx
  refine ⟨h.center_unmoved hk, ?_⟩
  have hh := h.radius_upper
  rw [hk, pow_zero, mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hF']) hB.le)

/-- The attached family and centered root bounds, uniformly at the large
hierarchy scales. -/
theorem enlargement_attachment_threshold (hd : 3 ≤ d)
    (hSep : 100000002 * (2 * cRad d * cAttach d) ≤ K.rSep) (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S (n + 1) H →
        (∀ m (i : Fin 7), EnlargementPhaseFacts H (enlargementDilationBudget d m i.succ.val)
          m (phaseTopGen m i) (wBalls m H i.castSucc) (wBalls m H i.succ)) ∧
        (∀ i : Fin 8, IsAttachedUnion S H (varthetaD d) (wBalls n H i) ∧
          ∀ B ∈ wBalls n H i, EnlargementBallBounds H B ∧
            (IsRootBall (wBalls n H i) B →
              B.center = B.label.center ∧ B.radius ≤ 1.501 * B.label.radius)) ∧
        gHole S ≤ 1 / 100000000 := by
  obtain ⟨M, hM⟩ := enlargement_stage_threshold hd hSep hα
  obtain ⟨G, hG⟩ := enlargement_gHole_threshold (K := K) hα
    (show (0 : ℝ) < 1 / 100000000 by norm_num)
  refine ⟨max M G, fun S hS n H hH => ?_⟩
  obtain ⟨hP, hHist, hComp, hSmall⟩ := hM S ((le_max_left _ _).trans hS) n H hH
  have hTiny := hG S ((le_max_right _ _).trans hS)
  refine ⟨hP, ?_, hTiny⟩
  intro i
  let W := wBalls n H i
  have hBounds := enlargement_wBalls_bounds hd hH.1 hP n i
  have hβ (β : Label d) (hβ : β ∈ H) : 0 < β.radius := (hH.1.1 _ hβ).1
  have hPos (B : LBall d) (hB : B ∈ W) : 0 < B.radius :=
    (mul_pos (by norm_num) (hβ _ (hBounds B hB).label_mem)).trans_le (hBounds B hB).radius_lower
  have hA : 0 < 1.51 * cAttach d :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (enlargement_cAttach_one_le d))
  let Rcap := 1.51 * cAttach d * S.r (n + 1)
  have hCap (B : LBall d) (hB : B ∈ W) : B.radius ≤ Rcap :=
    (hBounds B hB).radius_upper.trans (mul_le_mul_of_nonneg_left
      (enlargement_label_radius_le hH (hBounds B hB).label_mem) hA.le)
  have hCap' : 0 ≤ Rcap := mul_nonneg hA.le (hierarchy_radius_pos S _).le
  have hinj := injOn_label_wBalls H n i
  have hGap (A : LBall d) (hA : A ∈ W) (B : LBall d) (hB : B ∈ W)
      (he : A.label.generation < B.label.generation) :
      A.radius ≤ gHole S * B.radius := (hComp A B (hBounds A hA) (hBounds B hB)).1 he
  have hSep (A : LBall d) (hA : A ∈ W) (B : LBall d) (hB : B ∈ W) (hn : A ≠ B)
      (he : A.label.generation = B.label.generation) :
      100000000 * (A.radius + B.radius) ≤ vecEuclideanNorm (A.center - B.center) :=
    (hComp A B (hBounds A hA) (hBounds B hB)).2 (fun he => hn (hinj hA hB he)) he
  have hI := wBalls_clauseI hd hH.1 hCap hPos
    (fun A hA B hB he => (hGap A hA B hB he).trans (mul_le_mul_of_nonneg_right hSmall (hPos B hB).le))
    (fun A hA B hB hn he => (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 100000000)
      (add_nonneg (hPos A hA).le (hPos B hB).le)).trans (hSep A hA B hB hn he))
  have hG0 : 0 ≤ gHole S := by
    unfold gHole gammaStar
    have hc : 0 < cRad d := by unfold cRad; positivity
    have hca := zero_lt_one.trans_le (enlargement_cAttach_one_le d)
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (hierarchy_radius_pos S _).le _)
  have hII := attachedClauseII_of_clauseI hd
    (fun B hB => (hH.1.1 _ (hBounds B hB).label_mem).2.2) hCap' hCap hPos hG0
    (hTiny.trans (by norm_num)) hGap hSep hI
  refine ⟨⟨enlargement_bounds_rescaled hβ hinj hBounds, hI, hII⟩, fun B hB => ⟨hBounds B hB, ?_⟩⟩
  intro hRoot
  obtain ⟨k, hk⟩ := hHist i B hB
  have hF : 1 ≤ enlargementDilationBudget d n i.val := by
    unfold enlargementDilationBudget
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ ?_) (one_le_pow₀ ?_)
    · simpa only [Finset.prod_const_one] using
        (Finset.prod_le_prod₀ (s := Finset.range n) (f := fun _ => (1 : ℝ))
          (g := fun k => 1 + muStage d k) (fun _ _ => zero_le_one)
          (fun k _ => by linarith only [muStage_nonneg d k]))
    · linarith only [muStage_nonneg d n]
  exact enlargement_root_of_history hk hRoot hF
    (enlargementDilationBudget_le hd (Nat.le_of_lt_succ i.isLt)) (hβ _ (hBounds B hB).label_mem)

/-- **`p.enlargement`(a)** (Section 7). -/
theorem enlargement_attached (hd : 3 ≤ d) :
    ForEnlargement d fun _ _ S n H => ∀ i : Fin 8,
      IsAttachedUnion S H (varthetaD d) (wBalls n H i) ∧
        ∀ B ∈ wBalls n H i, 1.10 * B.label.radius ≤ B.radius ∧
          B.radius ≤ 1.51 * cAttach d * B.label.radius ∧
          PDE.vecEuclideanNorm (B.center - B.label.center) < B.radius := by
  apply forHierarchyScales_of_threshold (100000002 * (2 * cRad d * cAttach d))
  intro K hSep α hα _
  obtain ⟨M, hM⟩ := enlargement_attachment_threshold hd hSep hα
  refine ⟨M, fun S hS n H hH i => ?_⟩
  obtain ⟨hA, hb⟩ := (hM S hS n H hH).2.1 i
  exact ⟨hA, fun B hB => ⟨(hb B hB).1.radius_lower, (hb B hB).1.radius_upper,
    (hb B hB).1.center_bound⟩⟩

end IsotropicDrift.Construction

end
