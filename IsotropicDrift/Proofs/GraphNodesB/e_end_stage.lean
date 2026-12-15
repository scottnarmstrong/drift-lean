/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Cover.ScaleFacts
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage

/-!
# Graph node `e.end.stage`

Section 15: `N(R) = max {n ∈ ℕ₀ : r_n ≤ R^{1-τ/4}}`, and `N(R) = 0` if the set is
empty, so that the stage `n(m)` of `e.ind.stage` is `N(3^m)`.

`N(R)` is `Cover.stageOf` (a supremum in `ℕ`); `n(m)` is `ScaleParameters.stage`.
-/

public section

namespace IsotropicDrift.GraphNodesB

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- **`e.end.stage`** (Section 15): `N(R)` is the maximum of
`{n : r_n ≤ R^{1-τ/4}}` if this set is nonempty and `0` if it is empty, and
`n(m) = N(3^m)`. -/
theorem graphNodeB_e_end_stage (S : ScaleParameters K α) (R : ℝ) :
    ({n : ℕ | S.r n ≤ R ^ (1 - K.tau α / 4)}.Nonempty →
        IsGreatest {n : ℕ | S.r n ≤ R ^ (1 - K.tau α / 4)} (Cover.stageOf S R)) ∧
      ({n : ℕ | S.r n ≤ R ^ (1 - K.tau α / 4)} = ∅ → Cover.stageOf S R = 0) ∧
      ∀ m : ℕ, S.stage m = Cover.stageOf S ((3 : ℝ) ^ m) := by
  refine ⟨fun ⟨n, hn⟩ => ⟨Cover.r_stageOf_le S hn, fun k hk => Cover.le_stageOf S hk⟩,
    fun h => ?_, fun m => (Cover.stageOf_three_pow S m).symm⟩
  unfold Cover.stageOf
  rw [h]
  exact csSup_empty

end IsotropicDrift.GraphNodesB

end
