/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.Attachment
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.Enlargement.Trials
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Tactic.Linarith

/-!
# Upper and lower inclusions for the phase unions
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem wSet_step_of_phase {m : ℕ} {H : Set (Label d)} {i : Fin 7} {F : ℝ}
    (h : EnlargementPhaseFacts H F m (phaseTopGen m i) (wBalls m H i.castSucc) (wBalls m H i.succ)) :
    wSet m H i.castSucc ⊆ wSet m H i.succ := by
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
  have hr : 0 ≤ B.radius :=
    (vecEuclideanNorm_nonneg (x - B.center)).trans (le_of_lt hxB)
  have hδ : x ∈ (B.dilate (1 + muStage d m / 4)).ball := by
    change vecEuclideanNorm (x - B.center) < (1 + muStage d m / 4) * B.radius
    change vecEuclideanNorm (x - B.center) < B.radius at hxB
    have hμ := mul_nonneg (div_nonneg (muStage_nonneg d m) (by norm_num : 0 ≤ (4 : ℝ))) hr
    linarith only [hxB, hμ]
  obtain ⟨C, hC, hc⟩ := mem_iUnion₂.mp (h.buffer B hB hδ)
  exact mem_iUnion₂_of_mem hC.1 hc

private theorem removedBalls_union_mono {H : Set (Label d)}
    (hs : ∀ m (i : Fin 7), EnlargementPhaseFacts H (enlargementDilationBudget d m i.succ.val)
      m (phaseTopGen m i) (wBalls m H i.castSucc) (wBalls m H i.succ)) :
    Monotone (fun m => ballsUnion (removedBalls H m)) := by
  apply monotone_nat_of_le_succ
  intro m
  have hi (i : Fin 8) : wSet m H 0 ⊆ wSet m H i :=
    Fin.induction (motive := fun i => wSet m H 0 ⊆ wSet m H i) subset_rfl
      (fun i hi => hi.trans (wSet_step_of_phase (hs m i))) i
  rw [← wSet_zero, ← wSet_seven]
  exact hi 7

private theorem union_subset_nominal_of_roots {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {W : Set (LBall d)} {H : Set (Label d)} {m : ℕ}
    (hII : AttachedClauseII S W) (hg : gHole S ≤ 1 / 100000000)
    (hRoot : ∀ R ∈ W, IsRootBall W R →
      R.label ∈ upTo H m ∧ R.center = R.label.center ∧ R.radius ≤ 1.501 * R.label.radius) :
    ballsUnion W ⊆ ballUnion 1.51 (upTo H m) := by
  intro x hx
  let D := connectedComponentIn (ballsUnion W) x
  have hD : D ∈ components (ballsUnion W) := ⟨x, hx, rfl⟩
  obtain ⟨⟨R, hr, _⟩, hsub⟩ := hII.1 D hD
  obtain ⟨hβ, hcenter, hrad⟩ := hRoot R hr.1 hr.2.1
  have hd : x ∈ eBall R.center ((1 + 10 * Real.sqrt (gHole S)) * R.radius) :=
    hsub R hr (mem_connectedComponentIn hx)
  have hSq : Real.sqrt (gHole S) ≤ 1 / 10000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hg.trans_eq (by norm_num)⟩
  have hR : 0 ≤ R.radius := by
    have hw := hr.2.2
    have hplus : 0 < 1 + 10 * Real.sqrt (gHole S) := by positivity
    have hp := (vecEuclideanNorm_nonneg (x - R.center)).trans_lt hd
    exact (pos_of_mul_pos_right hp hplus.le).le
  have hnom : 0 ≤ R.label.radius := by linarith only [hrad, hR]
  have hfac : 1 + 10 * Real.sqrt (gHole S) ≤ 1.001 := by linarith only [hSq]
  have hprod : (1 + 10 * Real.sqrt (gHole S)) * R.radius ≤ 1.51 * R.label.radius := calc
    _ ≤ 1.001 * R.radius := mul_le_mul_of_nonneg_right hfac hR
    _ ≤ 1.001 * (1.501 * R.label.radius) := mul_le_mul_of_nonneg_left hrad (by norm_num)
    _ ≤ _ := by linarith only [hnom]
  refine mem_iUnion₂_of_mem hβ ?_
  change vecEuclideanNorm (x - R.label.center) < _
  rw [← hcenter]
  exact (show vecEuclideanNorm (x - R.center) < _ from hd).trans_le hprod

/-- **`p.enlargement`(c)** (Section 7). -/
theorem enlargement_inclusions (hd : 3 ≤ d) :
    ForEnlargement d fun _ _ _ n H =>
      wSet n H 4 ⊆ ballUnion 1.51 (upTo H n) ∧
        ballUnion 1.10 (upTo H (n + 1) \ upTo H n) ⊆ wSet n H 6 ∧
        ballUnion 1.50 (upTo H (n + 1)) ⊆ wSet n H 7 ∧
        wSet n H 7 ⊆ ballUnion 1.51 (upTo H (n + 1)) := by
  apply forHierarchyScales_of_threshold (100000002 * (2 * cRad d * cAttach d))
  intro K hSep α hα _
  obtain ⟨M, hM⟩ := enlargement_attachment_threshold hd hSep hα
  refine ⟨M, fun S hS n H hH => ?_⟩
  obtain ⟨hs, hb, hg⟩ := hM S hS n H hH
  have hup (i : Fin 8) :
      wSet n H i ⊆ ballUnion 1.51 (upTo H (if i.val < 6 then n else n + 1)) := by
    refine union_subset_nominal_of_roots (hb i).1.2.2 hg fun R hR hr => ?_
    exact ⟨⟨((hb i).2 R hR).1.label_mem, enlargement_generation_le n H i R hR⟩,
      ((hb i).2 R hR).2 hr⟩
  refine ⟨hup 4, ?_, ?_, hup 7⟩
  · intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    have hgen : β.generation = n + 1 := by
      have h₁ := hβ.1.2
      have h₂ : ¬ β.generation ≤ n := fun h => hβ.2 ⟨hβ.1.1, h⟩
      omega
    let B : LBall d := ⟨β, β.center, 1.10 * β.radius⟩
    have hB : B ∈ wBalls n H 6 :=
      (wBalls_contains_newTop n H).1 ⟨β, ⟨hβ.1.1, hgen⟩, rfl⟩
    exact mem_iUnion₂_of_mem hB hxβ
  · intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    have hgen := (hH.1.1 β hβ.1).2.1
    let m := β.generation - 1
    have hEq : m + 1 = β.generation := by dsimp [m]; omega
    let B : LBall d := ⟨β, β.center, 1.50 * β.radius⟩
    have hB : B ∈ wBalls m H 7 :=
      (wBalls_contains_newTop m H).2 ⟨β, ⟨hβ.1, hEq.symm⟩, rfl⟩
    have hxW : x ∈ wSet m H 7 := mem_iUnion₂_of_mem hB hxβ
    rw [wSet_seven] at hxW ⊢
    exact removedBalls_union_mono hs (hEq.symm ▸ hβ.2) hxW

end IsotropicDrift.Construction

end
