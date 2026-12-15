/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Proofs.Enlargement.Trials
import IsotropicDrift.Proofs.Enlargement.Bookkeeping

/-!
# Uniqueness and local finiteness of labelled phase balls
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem injOn_label_rebuildPhase {n N : ℕ} {top prev : Set (LBall d)}
    (htop : ∀ B ∈ top, B.label.generation = N)
    (hti : InjOn LBall.label top) (hpi : InjOn LBall.label prev) :
    InjOn LBall.label (rebuildPhase n N top prev) := by
  intro B hB C hC he
  rw [rebuildPhase_eq _ _ _ _ htop] at hB hC
  rcases hB with hB | ⟨B₀, hB₀, hgenB, hrebB⟩
  · rcases hC with hC | ⟨C₀, _, hgenC, hrebC⟩
    · exact hti hB hC he
    · rw [← hrebC.1, ← he, htop B hB] at hgenC
      exact (Nat.lt_irrefl _ hgenC).elim
  · rcases hC with hC | ⟨C₀, hC₀, _, hrebC⟩
    · rw [← hrebB.1, he, htop C hC] at hgenB
      exact (Nat.lt_irrefl _ hgenB).elim
    · have hprev : B₀ = C₀ := hpi hB₀ hC₀ ((hrebB.1.symm.trans he).trans hrebC.1)
      subst C₀
      exact isRebuilt_unique hrebB hrebC

private theorem injOn_label_dilatePhase (n : ℕ) (prev : Set (LBall d))
    (hprev : InjOn LBall.label prev) :
    InjOn LBall.label (rebuildPhase n n (dilateTop n prev) prev) := by
  refine injOn_label_rebuildPhase ?_ ?_ hprev
  · rintro _ ⟨B, ⟨_, hg⟩, rfl⟩
    exact hg
  · rintro _ ⟨B, ⟨hB, _⟩, rfl⟩ _ ⟨C, ⟨hC, _⟩, rfl⟩ he
    exact congrArg _ (hprev hB hC he)

private theorem injOn_label_newPhase (n : ℕ) (H : Set (Label d)) (c : ℝ)
    (prev : Set (LBall d)) (hprev : InjOn LBall.label prev) :
    InjOn LBall.label (rebuildPhase n (n + 1) (newTop n H c) prev) := by
  refine injOn_label_rebuildPhase ?_ ?_ hprev
  · rintro _ ⟨β, ⟨_, hg⟩, rfl⟩
    exact hg
  · rintro _ ⟨β, _, rfl⟩ _ ⟨γ, _, rfl⟩ h
    exact congrArg (fun β : Label d => (⟨β, β.center, c * β.radius⟩ : LBall d)) h

theorem injOn_label_wBalls (H : Set (Label d)) (n : ℕ) (i : Fin 8) :
    InjOn LBall.label (wBalls n H i) := by
  have hphase (k : ℕ) (h₀ : InjOn LBall.label (removedBalls H k)) :
      ∀ j, InjOn LBall.label (wBalls k H j) := by
    have h₁ := injOn_label_dilatePhase k _ h₀
    have h₂ := injOn_label_dilatePhase k _ h₁
    have h₃ := injOn_label_dilatePhase k _ h₂
    have h₄ := injOn_label_dilatePhase k _ h₃
    have h₅ := injOn_label_dilatePhase k _ h₄
    have h₆ := injOn_label_newPhase k H 1.10 _ h₅
    have h₇ := injOn_label_newPhase k H 1.50 _ h₆
    intro j
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₇
  have hremoved (k : ℕ) : InjOn LBall.label (removedBalls H k) := by
    induction k with
    | zero => exact injOn_empty _
    | succ k ih => exact hphase k ih 7
  exact hphase n (hremoved n) i

theorem finite_wBalls_center_in_of_radius_le {H : Set (Label d)} {m n : ℕ}
    (hH : IsHierarchy m H) {i : Fin 8} {R : ℝ}
    (hR : ∀ B ∈ wBalls n H i, B.radius ≤ R)
    (E : Set (Vec d)) (hE : Bornology.IsBounded E) :
    {B ∈ wBalls n H i | B.center ∈ E}.Finite := by
  obtain ⟨L, hL⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Vec d)).mp hE
  let F := Metric.closedBall (0 : Vec d) (R + L)
  apply Finite.of_finite_image (f := LBall.label) _
    ((injOn_label_wBalls H n i).mono (fun _ h => h.1))
  apply (hH.2 F Metric.isBounded_closedBall).subset
  rintro _ ⟨B, ⟨hB, hBE⟩, rfl⟩
  obtain ⟨hβ, _, hdist⟩ := wBalls_label_mem_radius_lower (fun β h => (hH.1 β h).1) n i B hB
  refine ⟨hβ, ?_⟩
  have hcenter := Metric.mem_closedBall.mp (hL hBE)
  change dist B.label.center (0 : Vec d) ≤ R + L
  have hstep : dist B.label.center B.center ≤ R := by
    rw [dist_comm, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans (hdist.le.trans (hR B hB))
  exact (dist_triangle B.label.center B.center 0).trans (add_le_add hstep hcenter)


end IsotropicDrift.Construction

end
