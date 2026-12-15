/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift.Construction.StepRel
import IsotropicDrift.Construction.MergeFun

/-!
# Sanity checks of the repair (proved; edge stages and the empty list)

At outputs `t ≤ 8` there are no groups, no new labels, no new region and no omissions (Section 13): for `n < 8` the step reduces to the update. The merge of the empty list is empty.
-/

open MeasureTheory Filter Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

example (c : RepairCtx d) (n : ℕ) (hn : n < 8) :
    c.admitted n = ∅ ∧ c.newLabels n = ∅ ∧ c.newRegion n = ∅ ∧ c.omissions n = ∅ := by
  have hadm : c.admitted n = ∅ := by
    ext γ
    simp only [RepairCtx.admitted, RepairCtx.admittedWith, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]
    omega
  refine ⟨hadm, ?_, ?_, ?_⟩
  · ext β
    simp [RepairCtx.newLabels, hadm]
  · ext x
    simp [RepairCtx.newRegion, hadm]
  · ext e
    simp only [RepairCtx.omissions, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega

example {ι : Type} (D : ℝ) (W : ℕ) : mergeOutput D W (∅ : Set (MBall d ι)) = ∅ := by
  have h : ∀ j, mergeRoundsFn D W (∅ : Set (MBall d ι)) j = ∅ := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      ext b
      simp [mergeRoundsFn, mergeRoundSet, ih]
  unfold mergeOutput
  exact h _

end IsotropicDrift.Construction
