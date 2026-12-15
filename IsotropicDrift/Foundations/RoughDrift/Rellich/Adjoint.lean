/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import IsotropicDrift.Foundations.RoughDrift.Rellich.FiniteNets
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Schauder compactness for real continuous duals

Used in the compactness of the drift operator (Lemma `l.rough`(i)). The dual unit ball restricts
to an equicontinuous family on the compact image closure of the primal unit ball.
-/

public section

open Set

namespace IsotropicDrift.Foundations.RoughDrift.Rellich

/-- Precomposition by a compact real operator is compact on continuous duals. -/
theorem isCompactOperator_precomp_dual
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} (hT : IsCompactOperator T) :
    IsCompactOperator (ContinuousLinearMap.precomp ℝ T :
      (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) := by
  let A : Set (F →L[ℝ] ℝ) := Metric.closedBall 0 1
  let K : Set F := closure (Set.image T.toLinearMap (Metric.closedBall 0 1))
  have hTL : IsCompactOperator T.toLinearMap := hT
  have hK : IsCompact K := hTL.isCompact_closure_image_closedBall (f := T.toLinearMap) 1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hKbound : K ⊆ Metric.closedBall 0 ‖T‖ := by
    apply closure_minimal _ Metric.isClosed_closedBall
    rintro _ ⟨x, hx, rfl⟩
    change T x ∈ Metric.closedBall _ _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact T.unit_le_opNorm x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  have hC (a : A) : ‖a.val‖ ≤ 1 := by
    simpa only [A, Metric.mem_closedBall, dist_zero_right] using a.property
  let C := max 1 ‖T‖
  have hc1 : 1 ≤ C := le_max_left _ _
  have hcb (a : A) (x : K) : ‖a.val x.val‖ ≤ C := by
    have hx : ‖x.val‖ ≤ ‖T‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hKbound x.property
    calc
      ‖a.val x.val‖ ≤ ‖a.val‖ * ‖x.val‖ := a.val.le_opNorm _
      _ ≤ 1 * ‖T‖ := mul_le_mul (hC a) hx (norm_nonneg _) zero_le_one
      _ ≤ C := by rw [one_mul]; exact le_max_right _ _
  let g : A → BoundedContinuousFunction K ℝ := fun a =>
    ⟨⟨fun x => a.val x.val, a.val.continuous.comp continuous_subtype_val⟩,
      ⟨2 * C, fun x y => (dist_le_norm_add_norm _ _).trans
        (by linarith [hcb a x, hcb a y])⟩⟩
  have hdb (a : A) (x y : K) :
      dist (g a x) (g a y) ≤ C * dist x y := by
    change dist (a.val x.val) (a.val y.val) ≤ C * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (a.val.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hC a).trans hc1) (norm_nonneg _))
  have hg : TotallyBounded (range g) :=
    totallyBounded_range_of_lipschitz hcb hdb
  let J : (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ T
  let f : A → E →L[ℝ] ℝ := fun a => J a.val
  have hcomp : ∀ a b, dist (f a) (f b) ≤ dist (g a) (g b) := by
    intro a b
    rw [dist_eq_norm]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm dist_nonneg
    intro x hx
    have hTK : T x ∈ K :=
      subset_closure ⟨x, by simp only [Metric.mem_closedBall, dist_zero_right, hx, le_rfl], rfl⟩
    exact BoundedContinuousFunction.dist_coe_le_dist (f := g a) (g := g b) ⟨T x, hTK⟩
  have hf : TotallyBounded (range f) := Metric.totallyBounded_iff.mpr fun ε hε =>
    exists_finite_cover_of_dist_le hg hε zero_le_one fun a b =>
      by simpa only [zero_add, one_mul] using hcomp a b
  suffices hJ : IsCompactOperator J.toLinearMap by exact hJ
  apply (isCompactOperator_iff_image_closedBall_subset_compact J.toLinearMap
    (r := 1) zero_lt_one).mpr
  refine ⟨closure (range f), hf.closure.isCompact_of_isClosed isClosed_closure, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact subset_closure (mem_range_self (⟨a, ha⟩ : A))

end IsotropicDrift.Foundations.RoughDrift.Rellich
