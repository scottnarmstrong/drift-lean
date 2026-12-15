/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import IsotropicDrift.Foundations.HarnackCore.BallTools
import Mathlib.Topology.Metrizable.Basic

/-!
# From local to global essential supremum bounds

A bound `|f| ≤ T` a.e. on `B_r(y)` for every `y ∈ S` bounds `‖f‖_{L^∞(S)}` by `T`: a countable dense
subset of `S` gives a countable cover by the balls (Section 11, "`y ∈ V_{ϱ+γ/2}`").
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- **Countable cover**: a local a.e. bound on balls centred in `S` bounds the supremum on `S`. -/
theorem ovSup_essSup_of_cover {S : Set (Vec d)} {r : ℝ} (hr : 0 < r) {f : Vec d → ℝ}
    {T : ℝ≥0∞} (hf : AEStronglyMeasurable f (volume.restrict S))
    (h : ∀ y ∈ S, ∀ᵐ x ∂volume.restrict (eBall y r), ‖f x‖ₑ ≤ T) :
    eLpNorm f ⊤ (volume.restrict S) ≤ T := by
  obtain ⟨D, hDS, hDc, hSD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hcov : S ⊆ ⋃ y ∈ D, eBall y r := by
    intro x hx
    have hopen := Foundations.HarnackCore.isOpen_eBall x hr
    have hxe : x ∈ eBall x r := by
      show vecEuclideanNorm (x - x) < r
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; exact hr
    obtain ⟨y, hy, hyD⟩ := mem_closure_iff.mp (hSD hx) _ hopen hxe
    refine mem_iUnion₂.mpr ⟨y, hyD, ?_⟩
    show vecEuclideanNorm (x - y) < r
    rw [vecEuclideanNorm_sub_comm]; exact hy
  have hae : ∀ᵐ x ∂volume.restrict (⋃ y ∈ D, eBall y r), ‖f x‖ₑ ≤ T :=
    (ae_restrict_biUnion_iff (fun y => eBall y r) hDc _).mpr fun y hy => h y (hDS hy)
  have hS : ∀ᵐ x ∂volume.restrict S, ‖f x‖ₑ ≤ T := ae_restrict_of_ae_restrict_of_subset hcov hae
  rw [eLpNorm_exponent_top hf]
  exact eLpNormEssSup_le_of_ae_enorm_bound hS

end IsotropicDrift.UpdateOverlap

end
