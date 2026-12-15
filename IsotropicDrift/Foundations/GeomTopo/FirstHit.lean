/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.LocallyFinite

/-! # First hit of a closed set along a path (X-first-hit)

Statements used in Section 7 ("stop at the first point `q` where the circle meets
the closure of a retained higher ball", "its first point outside `U` comes after the start and
lies on `∂U`", "a segment … crosses `∂U` … on the sphere of a ball of `T`").

* `exists_first_hit`: a path `γ : [0,1] → X` meeting a closed set `K` has a first hit time;
* `exists_first_exit_frontier`: a path from `U` (open) to its complement leaves `U` for the
  first time at a point of `∂U` (after the start, with `γ s ∈ U` before);
* `exists_segment_frontier`: the same for the segment from `x ∈ U` to `y ∉ U`;
* `exists_first_hit_sphere`: for a *locally finite* family of closed balls, a path from
  outside their union to a point of the union first meets the union at a point lying on the sphere
  of every ball of the family that contains it.
-/

public section

open Set Filter Topology

namespace IsotropicDrift.Foundations

section Path

variable {X : Type*} [TopologicalSpace X] {γ : ℝ → X}

/-- A path meeting a closed set `K` has a first hit time. -/
theorem exists_first_hit (hγ : ContinuousOn γ (Icc 0 1)) {K : Set X} (hK : IsClosed K)
    (h : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ K) :
    ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ K ∧ ∀ s ∈ Icc (0 : ℝ) 1, s < t → γ s ∉ K := by
  have hA : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' K) :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hK
  obtain ⟨t₀, ht₀, hK₀⟩ := h
  obtain ⟨t, ht, hmin⟩ := (isCompact_Icc.of_isClosed_subset hA inter_subset_left).exists_isLeast
    ⟨t₀, ht₀, hK₀⟩
  refine ⟨t, ht.1, ht.2, fun s hs hst hsK => ?_⟩
  exact absurd (hmin ⟨hs, hsK⟩) (not_le.mpr hst)

/-- A path from the open set `U` to a point outside `U` leaves `U` for the first time at a point of
`∂U`, at a positive time, after being in `U`. -/
theorem exists_first_exit_frontier (hγ : ContinuousOn γ (Icc 0 1)) {U : Set X} (hU : IsOpen U)
    (h0 : γ 0 ∈ U) (h1 : γ 1 ∉ U) :
    ∃ t ∈ Ioc (0 : ℝ) 1, γ t ∈ frontier U ∧ ∀ s ∈ Ico (0 : ℝ) t, γ s ∈ U := by
  obtain ⟨t, ht, htK, hbefore⟩ := exists_first_hit hγ hU.isClosed_compl
    ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have htU : γ t ∉ U := htK
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · exact absurd (h ▸ h0) htU
    · exact h
  have hbef : ∀ s ∈ Ico (0 : ℝ) t, γ s ∈ U := fun s hs => by
    by_contra hsU
    exact hbefore s ⟨hs.1, hs.2.le.trans ht.2⟩ hs.2 hsU
  refine ⟨t, ⟨ht0, ht.2⟩, ?_, hbef⟩
  rw [hU.frontier_eq]
  refine ⟨?_, htU⟩
  have hne : (𝓝[Ico (0 : ℝ) t] t).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT ht0]
    infer_instance
  have hcw : ContinuousWithinAt γ (Ico (0 : ℝ) t) t :=
    (hγ t ht).mono (fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩)
  exact mem_closure_of_tendsto hcw.tendsto (eventually_of_mem self_mem_nhdsWithin hbef)

end Path

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The segment from `x ∈ U` to `y ∉ U` (`U` open) crosses `∂U` (Section 7: "a segment … crosses
`∂U`"), first at a point of `∂U`, with the earlier part of the segment in `U`. -/
theorem exists_segment_frontier {U : Set E} (hU : IsOpen U) {x y : E} (hx : x ∈ U) (hy : y ∉ U) :
    ∃ t ∈ Ioc (0 : ℝ) 1, x + t • (y - x) ∈ frontier U ∧
      ∀ s ∈ Ico (0 : ℝ) t, x + s • (y - x) ∈ U := by
  have hc : Continuous fun t : ℝ => x + t • (y - x) := by fun_prop
  exact exists_first_exit_frontier hc.continuousOn hU (by simpa using hx) (by simpa using hy)

end Segment

section Balls

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {ι : Type*}

/-- **First hit of a locally finite family of closed balls.** If the path starts outside
`⋃ closedBall (c i) (ρ i)` (a closed set for a locally finite family) and ends inside it, there is a
first hit time `t > 0`, and `γ t` lies on the sphere of every ball of the family containing it. -/
theorem exists_first_hit_sphere (hγ : ContinuousOn γ (Icc 0 1)) {c : ι → X} {ρ : ι → ℝ}
    (hlf : LocallyFinite fun i => Metric.closedBall (c i) (ρ i))
    (h0 : γ 0 ∉ ⋃ i, Metric.closedBall (c i) (ρ i))
    (h1 : γ 1 ∈ ⋃ i, Metric.closedBall (c i) (ρ i)) :
    ∃ t ∈ Ioc (0 : ℝ) 1, γ t ∈ ⋃ i, Metric.closedBall (c i) (ρ i) ∧
      (∀ s ∈ Ico (0 : ℝ) t, γ s ∉ ⋃ i, Metric.closedBall (c i) (ρ i)) ∧
      ∀ i, γ t ∈ Metric.closedBall (c i) (ρ i) → γ t ∈ Metric.sphere (c i) (ρ i) := by
  have hK : IsClosed (⋃ i, Metric.closedBall (c i) (ρ i)) :=
    hlf.isClosed_iUnion fun i => Metric.isClosed_closedBall
  obtain ⟨t, ht, htK, hbefore⟩ := exists_first_hit hγ hK ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · exact absurd (h ▸ htK) h0
    · exact h
  have hbef : ∀ s ∈ Ico (0 : ℝ) t, γ s ∉ ⋃ i, Metric.closedBall (c i) (ρ i) :=
    fun s hs => hbefore s ⟨hs.1, hs.2.le.trans ht.2⟩ hs.2
  refine ⟨t, ⟨ht0, ht.2⟩, htK, hbef, fun i hi => ?_⟩
  rw [Metric.mem_sphere]
  refine le_antisymm (Metric.mem_closedBall.mp hi) (not_lt.mp fun hlt => ?_)
  have hne : (𝓝[Ico (0 : ℝ) t] t).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT ht0]
    infer_instance
  have hcw : ContinuousWithinAt γ (Ico (0 : ℝ) t) t :=
    (hγ t ht).mono (fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩)
  have hev : ∀ᶠ s in 𝓝[Ico (0 : ℝ) t] t, γ s ∈ Metric.ball (c i) (ρ i) :=
    hcw.tendsto.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hlt))
  obtain ⟨s, hs1, hs2⟩ := (hev.and self_mem_nhdsWithin).exists
  exact hbef s hs2 (mem_iUnion.mpr ⟨i, Metric.ball_subset_closedBall hs1⟩)

end Balls

end IsotropicDrift.Foundations
