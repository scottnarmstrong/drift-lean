/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.BallUnion
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.EuclideanBall.Basic
import PDEFoundation.Measure.NormalizedLp
import PDEFoundation.Measure.BallVolume

/-!
# Small geometric and measure-theoretic helpers for the Harnack inputs
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem harnack_euclideanBall_eq_eBall {x : Vec d} {r : ℝ} (hr : 0 < r) :
    euclideanBall x r = eBall x r := by
  ext w
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr]
  rfl

theorem harnack_isAdmissibleHierarchy_empty {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (n : ℕ) : IsAdmissibleHierarchy S n (∅ : Set (Label d)) := by
  refine ⟨⟨by simp, fun T _ => by simp⟩, by simp, by simp, fun k y => ?_⟩
  have : {β ∈ (∅ : Set (Label d)) | β.generation = k ∧ β.center ∈ cube y (S.r k)} = ∅ := by
    ext; simp
  rw [this]
  simp

theorem harnack_ballUnion_empty (θ : ℝ) : ballUnion θ (∅ : Set (Label d)) = ∅ := by
  simp [ballUnion]

theorem harnack_avgLpNorm_lt_top_of_memLp {U : Set (Vec d)} {p : ℝ≥0∞} {f : Vec d → ℝ}
    (hU : 0 < volume U) (hf : MemLp f p (volume.restrict U)) : avgLpNorm p U f < ∞ :=
  (memLp_normalizedVolumeOn_of_memLpOn hf hU).eLpNorm_lt_top

theorem harnack_volume_eBall_pos {x : Vec d} {r : ℝ} (hr : 0 < r) : 0 < volume (eBall x r) := by
  rw [← harnack_euclideanBall_eq_eBall hr]
  exact volume_euclideanBall_pos x hr

end IsotropicDrift.Construction

end
