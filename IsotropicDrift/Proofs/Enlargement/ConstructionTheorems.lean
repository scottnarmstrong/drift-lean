/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.ScaleBounds
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.Enlargement.Trials
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Tactic.Linarith

/-!
# The trial, terminal, and buffer theorems of `p.enlargement`
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem forEnlargement_of_phase_facts (hd : 3 ≤ d)
    {Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → ℕ → Set (Label d) → Prop}
    (h : ∀ K α (S : ScaleParameters K α) n H, IsAdmissibleHierarchy S (n + 1) H →
      (∀ i : Fin 7, EnlargementPhaseFacts H (enlargementDilationBudget d n i.succ.val)
        n (phaseTopGen n i) (wBalls n H i.castSucc) (wBalls n H i.succ)) → Ψ K α S n H) :
    ForEnlargement d Ψ := by
  apply forHierarchyScales_of_threshold (100000002 * (2 * cRad d * cAttach d))
  intro K hSep α hα _
  obtain ⟨N, hN⟩ := enlargement_stage_threshold hd hSep hα
  exact ⟨N, fun S hS n H hH => h K α S n H hH ((hN S hS n H hH).1 n)⟩

/-- (Section 7, Steps 3–4) A trial that is neither omitted nor retained has exactly
one next trial. -/
theorem enlargement_move_existsUnique (hd : 3 ≤ d) :
    ForEnlargement d fun _ _ _ n H => ∀ (i : Fin 7), ∀ B ∈ wBalls n H i.castSucc,
      B.label.generation < phaseTopGen n i →
      ¬ (B.dilate (1 + muStage d n / 4)).ball ⊆
        ballsUnion {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation} →
      ∀ (k : ℕ) (q : PDE.Vec d × ℝ),
      MoveChain {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation}
        (firstTrial n B) k q →
      ¬ eBall q.1 q.2 ⊆
        ballsUnion {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation} →
      ¬ IsRetainedTrial {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation} q →
      ∃! q' : PDE.Vec d × ℝ,
        MoveStep {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation} q q' := by
  apply forEnlargement_of_phase_facts hd
  intro _ _ _ _ _ _ h i B hB hgen _ k q hq
  exact ((h i).progress B hB hgen k q hq).2

/-- **`p.enlargement`, claim** (Section 7): in each phase a label is moved at most `J` times, and
every trial has `R ≤ 1.51 C_attach r̃_β` and `|p - x_β| < R`. -/
theorem enlargement_claim (hd : 3 ≤ d) :
    ForEnlargement d fun _ _ _ n H => ∀ (i : Fin 7), ∀ B ∈ wBalls n H i.castSucc,
      B.label.generation < phaseTopGen n i →
      ¬ (B.dilate (1 + muStage d n / 4)).ball ⊆
        ballsUnion {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation} →
      ∀ (k : ℕ) (q : PDE.Vec d × ℝ),
      MoveChain {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation}
        (firstTrial n B) k q →
      k ≤ jAttach d ∧ q.2 ≤ 1.51 * cAttach d * B.label.radius ∧
        PDE.vecEuclideanNorm (q.1 - B.label.center) < q.2 := by
  apply forEnlargement_of_phase_facts hd
  intro _ _ _ _ _ _ h i B hB hgen _ k q hq
  exact ((h i).progress B hB hgen k q hq).1

/-- (Section 7) The testing of a trial ends, in exactly one trial that is either omitted
(contained in the higher union) or retained. -/
theorem enlargement_terminal_existsUnique (hd : 3 ≤ d) :
    ForEnlargement d fun _ _ _ n H => ∀ (i : Fin 7), ∀ B ∈ wBalls n H i.castSucc,
      B.label.generation < phaseTopGen n i →
      ¬ (B.dilate (1 + muStage d n / 4)).ball ⊆
        ballsUnion {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation} →
      ∃! q : PDE.Vec d × ℝ,
        (∃ k, MoveChain {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation}
          (firstTrial n B) k q) ∧
        (eBall q.1 q.2 ⊆
            ballsUnion {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation} ∨
          IsRetainedTrial {C ∈ wBalls n H i.succ | B.label.generation < C.label.generation} q) := by
  apply forEnlargement_of_phase_facts hd
  intro _ _ _ n _ _ h i B hB hgen _
  exact terminal_existsUnique_of_progress (firstTrial n B) (jAttach d)
    (fun k q hq => ((h i).progress B hB hgen k q hq).1.1)
    (fun k q hq hn hr => (((h i).progress B hB hgen k q hq).2 hn hr).exists)

/-- **`p.enlargement`(b)** (Section 7), in the truncated form; `j = 0` is the untruncated one. -/
theorem enlargement_buffer (hd : 3 ≤ d) :
    ForEnlargement d fun _ _ _ n H => ∀ (i : Fin 7) (j : ℕ), ∀ B ∈ wBalls n H i.castSucc,
      j ≤ B.label.generation →
      (B.dilate (1 + muStage d n / 4)).ball ⊆
        ballsUnion {C ∈ wBalls n H i.succ | j ≤ C.label.generation} := by
  apply forEnlargement_of_phase_facts hd
  intro _ _ _ _ _ _ h i j B hB hgen
  exact ((h i).buffer B hB).trans
    (iUnion₂_mono' fun C hC => ⟨C, ⟨hC.1, hgen.trans hC.2⟩, subset_rfl⟩)

/-- **`p.enlargement`**, the open increasing chain `𝒰_n = 𝒲_0 ⊆ … ⊆ 𝒲_7 = 𝒰_{n+1}`
(Section 7). -/
theorem enlargement_chain (hd : 3 ≤ d) :
    ForEnlargement d fun _ _ _ n H =>
      (∀ i : Fin 8, IsOpen (wSet n H i)) ∧
        (∀ i : Fin 7, wSet n H i.castSucc ⊆ wSet n H i.succ) ∧
        wSet n H 0 = ballsUnion (removedBalls H n) ∧
        wSet n H 7 = ballsUnion (removedBalls H (n + 1)) := by
  apply forEnlargement_of_phase_facts hd
  intro _ _ _ n H hH h
  refine ⟨wSet_open n H, fun i x hx => ?_, wSet_zero n H, wSet_seven n H⟩
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
  have h₁ := (wBalls_label_mem_radius_lower (fun β hβ => (hH.1.1 _ hβ).1)
    n i.castSucc B hB).2.2
  have hp := (vecEuclideanNorm_nonneg _).trans_lt h₁
  have hδ := mul_nonneg (div_nonneg (muStage_nonneg d n) (by norm_num : 0 ≤ (4 : ℝ))) hp.le
  have hxδ : x ∈ (B.dilate (1 + muStage d n / 4)).ball := by
    change vecEuclideanNorm (x - B.center) < (1 + muStage d n / 4) * B.radius
    change vecEuclideanNorm (x - B.center) < B.radius at hxB
    linarith only [hxB, hδ]
  obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp ((h i).buffer B hB hxδ)
  exact mem_iUnion₂_of_mem hC.1 hxC

end IsotropicDrift.Construction

end
