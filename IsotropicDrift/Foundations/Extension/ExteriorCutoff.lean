/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorAverage
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A smooth radial exterior averaging weight

Section 4 of an earlier version. The squared Euclidean distance is smooth
on the library carrier, so a smooth transition gives a radial cutoff.
-/

public section

open Set PDE
open scoped NNReal

namespace IsotropicDrift.Foundations.Extension

/-- The radial weight used in the exterior fill, with transition between
squared distances four and nine. -/
@[expose] noncomputable def exteriorCutoff {d : ℕ} (x : Vec d) : ℝ :=
  Real.smoothTransition ((9 - euclideanSqDist x 0) / 5)

/-- The radial weight is smooth and globally Lipschitz and has the
support and normalization required by (E.6). -/
theorem exteriorCutoff_properties (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (exteriorCutoff (d := d)) ∧
      (∃ K : ℝ≥0, LipschitzWith K (exteriorCutoff (d := d))) ∧
      (∀ x : Vec d, exteriorCutoff x ∈ Icc (0 : ℝ) 1) ∧
      EqOn exteriorCutoff 1 (euclideanBall (0 : Vec d) 2) ∧
      EqOn exteriorCutoff 0 (euclideanBall (0 : Vec d) 3)ᶜ := by
  have hη : ContDiff ℝ (⊤ : ℕ∞) (exteriorCutoff (d := d)) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_euclideanSqDist_left 0)).div_const 5)
  have hzero : EqOn exteriorCutoff 0 (euclideanBall (0 : Vec d) 3)ᶜ := by
    intro x hx
    change ¬ euclideanSqDist x 0 < (3 : ℝ)^2 at hx
    exact Real.smoothTransition.zero_of_nonpos (by
      have h := le_of_not_gt hx
      change (9 - euclideanSqDist x 0) / 5 ≤ 0
      linarith)
  have hcompact : HasCompactSupport (exteriorCutoff (d := d)) := by
    apply HasCompactSupport.intro (K := euclideanClosedBall (0 : Vec d) 3)
      (isCompact_euclideanClosedBall 0 (by norm_num : (0 : ℝ) ≤ 3))
    intro x hx
    exact hzero (fun h => hx (euclideanBall_subset_euclideanClosedBall 0 3 h))
  refine ⟨hη, ContDiff.lipschitzWith_of_hasCompactSupport hcompact hη (by norm_num),
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, hzero⟩
  intro x hx
  change euclideanSqDist x 0 < (2 : ℝ)^2 at hx
  exact Real.smoothTransition.one_of_one_le (by
    change 1 ≤ (9 - euclideanSqDist x 0) / 5
    linarith)

end IsotropicDrift.Foundations.Extension
