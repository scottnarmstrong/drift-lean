/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Distances to countable unions of balls with measurable data

For countably many closed Euclidean balls whose centres, radii and presence depend measurably on a
parameter `a`, the distance from a point `x` to their union, and membership in the union of the
open or closed balls, are jointly measurable in `(a, x)` (Section 7). The distance to
the empty union is `∞`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations

variable {α ι : Type*} [MeasurableSpace α] {d : ℕ}

/-- The Euclidean norm on `PDE.Vec d` is measurable. -/
theorem measurable_vecEuclideanNorm :
    Measurable fun x : PDE.Vec d => PDE.vecEuclideanNorm x := by
  unfold PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot
  fun_prop

/-- The Euclidean distance from `x` to a measurably varying centre is jointly measurable. -/
theorem measurable_vecEuclideanNorm_sub {c : α → PDE.Vec d} (hc : Measurable c) :
    Measurable fun p : α × PDE.Vec d => PDE.vecEuclideanNorm (p.2 - c p.1) :=
  measurable_vecEuclideanNorm.comp (measurable_snd.sub (hc.comp measurable_fst))

variable [Countable ι] {S : α → Set ι} {c : α → ι → PDE.Vec d} {r : α → ι → ℝ}

/-- The quantity `inf_{i present} max (|x - cᵢ| - rᵢ) 0`, the Euclidean distance from `x` to the
union of the closed balls when all radii are nonnegative, is jointly measurable. -/
theorem measurable_iInf_ball_dist (hS : ∀ i, MeasurableSet {a | i ∈ S a})
    (hc : ∀ i, Measurable fun a => c a i) (hr : ∀ i, Measurable fun a => r a i) :
    Measurable fun p : α × PDE.Vec d =>
      ⨅ i, ⨅ (_ : i ∈ S p.1), ENNReal.ofReal (PDE.vecEuclideanNorm (p.2 - c p.1 i) - r p.1 i) := by
  classical
  refine Measurable.iInf fun i => ?_
  have hEq : (fun p : α × PDE.Vec d =>
        ⨅ (_ : i ∈ S p.1), ENNReal.ofReal (PDE.vecEuclideanNorm (p.2 - c p.1 i) - r p.1 i))
      = fun p => if i ∈ S p.1 then
          ENNReal.ofReal (PDE.vecEuclideanNorm (p.2 - c p.1 i) - r p.1 i) else ∞ := by
    funext p
    rw [iInf_eq_if]
  rw [hEq]
  exact Measurable.ite (measurable_fst (hS i))
    ((measurable_vecEuclideanNorm_sub (hc i)).sub ((hr i).comp measurable_fst)).ennreal_ofReal
    measurable_const

/-- Membership in a countable union of closed Euclidean balls is jointly measurable. -/
theorem measurableSet_mem_iUnion_closedBall (hS : ∀ i, MeasurableSet {a | i ∈ S a})
    (hc : ∀ i, Measurable fun a => c a i) (hr : ∀ i, Measurable fun a => r a i) :
    MeasurableSet {p : α × PDE.Vec d |
      ∃ i ∈ S p.1, PDE.vecEuclideanNorm (p.2 - c p.1 i) ≤ r p.1 i} := by
  have hEq : {p : α × PDE.Vec d | ∃ i ∈ S p.1, PDE.vecEuclideanNorm (p.2 - c p.1 i) ≤ r p.1 i}
      = ⋃ i, Prod.fst ⁻¹' {a | i ∈ S a}
          ∩ {p | PDE.vecEuclideanNorm (p.2 - c p.1 i) ≤ r p.1 i} := by
    ext p
    simp
  rw [hEq]
  exact MeasurableSet.iUnion fun i => (measurable_fst (hS i)).inter
    (measurableSet_le (measurable_vecEuclideanNorm_sub (hc i)) ((hr i).comp measurable_fst))

/-- Membership in a countable union of open Euclidean balls is jointly measurable. -/
theorem measurableSet_mem_iUnion_ball (hS : ∀ i, MeasurableSet {a | i ∈ S a})
    (hc : ∀ i, Measurable fun a => c a i) (hr : ∀ i, Measurable fun a => r a i) :
    MeasurableSet {p : α × PDE.Vec d |
      ∃ i ∈ S p.1, PDE.vecEuclideanNorm (p.2 - c p.1 i) < r p.1 i} := by
  have hEq : {p : α × PDE.Vec d | ∃ i ∈ S p.1, PDE.vecEuclideanNorm (p.2 - c p.1 i) < r p.1 i}
      = ⋃ i, Prod.fst ⁻¹' {a | i ∈ S a}
          ∩ {p | PDE.vecEuclideanNorm (p.2 - c p.1 i) < r p.1 i} := by
    ext p
    simp
  rw [hEq]
  exact MeasurableSet.iUnion fun i => (measurable_fst (hS i)).inter
    (measurableSet_lt (measurable_vecEuclideanNorm_sub (hc i)) ((hr i).comp measurable_fst))

end IsotropicDrift.Foundations
