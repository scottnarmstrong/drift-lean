/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Algebra.Order.Field

/-!
# Measurable inversion from countably many tests

The norm of the residual is determined by its evaluations on a countable
dense set of tests. A measurable choice of approximate solution from a dense
set converges by the lower bound on the operator at each parameter.
-/

public section

open Filter Set TopologicalSpace ContinuousLinearMap
open scoped Topology

namespace IsotropicDrift.Foundations.SolutionOperators

variable {Ω V : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [SeparableSpace V]

private theorem norm_dual_eq_iSup (L : V →L[ℝ] ℝ) :
    ‖L‖ = ⨆ n, ‖L (denseSeq V n)‖ / ‖denseSeq V n‖ := by
  let F : ℕ → ℝ := fun n => ‖L (denseSeq V n)‖ / ‖denseSeq V n‖
  have hF (n : ℕ) : F n ≤ ‖L‖ := by
    rcases (norm_nonneg (denseSeq V n)).eq_or_lt with hn | hn
    · simp only [F, ← hn, div_zero, norm_nonneg]
    · exact (div_le_iff₀ hn).mpr (L.le_opNorm _)
  have hB : BddAbove (range F) := ⟨‖L‖, by rintro _ ⟨n, rfl⟩; exact hF n⟩
  apply le_antisymm _ (ciSup_le hF)
  apply L.opNorm_le_bound (le_trans (div_nonneg (norm_nonneg _) (norm_nonneg _)) (le_ciSup hB 0))
  intro x
  refine (denseRange_denseSeq V).induction_on x
    (isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)) fun n => ?_
  rcases (norm_nonneg (denseSeq V n)).eq_or_lt with hn | hn
  · have h0 : denseSeq V n = 0 := norm_eq_zero.mp hn.symm
    simp only [h0, map_zero, norm_zero, mul_zero, le_rfl]
  · exact (div_le_iff₀ hn).mp (le_ciSup hB n)

/-- A dual norm is measurable whenever each fixed test evaluation is measurable. -/
theorem measurable_norm_dual (F : Ω → V →L[ℝ] ℝ)
    (hF : ∀ w, Measurable fun ω => F ω w) :
    Measurable fun ω => ‖F ω‖ := by
  simp_rw [norm_dual_eq_iSup]
  exact Measurable.iSup fun n => (hF _).norm.div_const _

/-- A measurable norm-topology limit can be selected from a pointwise
invertible bilinear equation using countably many residual tests. -/
theorem measurable_of_dual_equation [MeasurableSpace V] [BorelSpace V]
    (T : Ω → V →L[ℝ] V →L[ℝ] ℝ) (F : Ω → V →L[ℝ] ℝ) (u : Ω → V)
    (hT : ∀ v w, Measurable fun ω => T ω v w) (hF : ∀ w, Measurable fun ω => F ω w)
    (hu : ∀ ω, T ω (u ω) = F ω)
    (hbound : ∀ ω, ∃ δ > 0, ∀ x, δ * ‖x‖ ≤ ‖T ω x‖) :
    Measurable u := by
  classical
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hex (n : ℕ) (ω : Ω) : ∃ k, ‖T ω (denseSeq V k) - F ω‖ < ε n := by
    apply (denseRange_denseSeq V).exists_mem_open
      (s := {w | ‖T ω w - F ω‖ < ε n})
    · exact isOpen_lt (((T ω).continuous.sub continuous_const).norm) continuous_const
    · exact ⟨u ω, by simp only [mem_ofPred_eq, hu, sub_self, norm_zero, hε]⟩
  let k : ℕ → Ω → ℕ := fun n ω => Nat.find (hex n ω)
  have hk (n : ℕ) : Measurable (k n) := by
    apply measurable_find
    intro j
    exact measurableSet_lt (measurable_norm_dual (fun ω => T ω (denseSeq V j) - F ω) fun w => by
      simp only [sub_apply]
      exact (hT _ w).sub (hF w)) measurable_const
  let uₙ : ℕ → Ω → V := fun n ω => denseSeq V (k n ω)
  refine measurable_of_tendsto_metrizable (f := uₙ) (fun n =>
    (measurable_of_countable (denseSeq V)).comp (hk n)) (tendsto_pi_nhds.mpr fun ω => ?_)
  obtain ⟨δ, hδ, hb⟩ := hbound ω
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hε' : Tendsto (fun n => ε n / δ) atTop (𝓝 0) := by
    simpa only [zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const δ
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hε'
  apply (le_div_iff₀ hδ).2
  rw [mul_comm]
  refine (hb _).trans ?_
  rw [map_sub, hu]
  exact (Nat.find_spec (hex n ω)).le

end IsotropicDrift.Foundations.SolutionOperators
