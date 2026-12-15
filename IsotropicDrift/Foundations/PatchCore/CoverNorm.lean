/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Unnormalized estimates from a finite cover

This collects the ball estimates in Section 11.
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.PatchCore

open PDE

/-- The unnormalized norm on a set is bounded by the sum of the
unnormalized norms on a finite measurable cover (Section 11). -/
theorem patch_eLpNorm_le_sum_of_cover {d : ℕ} {ι : Type*} [Fintype ι]
    {q : ℝ≥0∞} (hq : 1 ≤ q) {U : Set (Vec d)} (hU : MeasurableSet U)
    {V : ι → Set (Vec d)} (hV : ∀ i, MeasurableSet (V i))
    (hcover : U ⊆ ⋃ i, V i)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U))
    (hfV : ∀ i, AEStronglyMeasurable f (volume.restrict (V i))) :
    eLpNorm f q (volume.restrict U) ≤ ∑ i, eLpNorm f q (volume.restrict (V i)) := by
  classical
  let g (i : ι) := (V i).indicator (fun x => |f x|)
  have hg (i : ι) (x : Vec d) : 0 ≤ g i x := by
    by_cases hx : x ∈ V i
    · simpa only [g, indicator_of_mem hx] using abs_nonneg (f x)
    · simp only [g, indicator_of_notMem hx, le_rfl]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU]
  refine (eLpNorm_mono_real ((aestronglyMeasurable_indicator_iff hU).mpr hf) (g := ∑ i, g i) ?_).trans ?_
  · intro x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
      rw [indicator_of_mem hx, Real.norm_eq_abs, ← indicator_of_mem hi (fun x => |f x|)]
      exact Finset.single_le_sum (fun j _ => hg j x) (Finset.mem_univ i)
    · rw [indicator_of_notMem hx, norm_zero]
      exact Finset.sum_nonneg fun j _ => hg j x
  · refine (eLpNorm_sum_le hq).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hV i)]
    exact eLpNorm_norm f (hfV i)

end IsotropicDrift.Foundations.PatchCore
