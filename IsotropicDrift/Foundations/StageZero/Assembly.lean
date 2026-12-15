/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Union of the two stage-zero failures -/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.StageZero

/-- The deterministic assembly in Section 10. The stage-zero
good event is the intersection of its excess and drift clauses (Section 6). -/
theorem failure_of_inter {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m₀ : ℕ) (excess drift : Set Ω)
    (hExcess : P excessᶜ ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-(m₀ : ℝ) ^ 2)))
    (hDrift : P driftᶜ ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-(m₀ : ℝ) ^ 2))) :
    P (excess ∩ drift)ᶜ ≤ ENNReal.ofReal (Real.exp (-(m₀ : ℝ) ^ 2)) := by
  rw [Set.compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add hExcess hDrift).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

end IsotropicDrift.StageZero
