/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.BoundedBorel
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Reconstruction from integrals on bounded Borel sets

A countable sequence of ball averages with measurably selected centres
recovers a locally integrable function almost everywhere on an open set.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)}

private noncomputable def radius (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private theorem tendsto_radius : Tendsto radius atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall radius_pos⟩
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

private theorem exists_center (n : ℕ) (x : PDE.Vec d) :
    ∃ k, dist x (denseSeq (PDE.Vec d) k) < radius n := by
  obtain ⟨k, hk⟩ := (denseRange_denseSeq (PDE.Vec d)).exists_dist_lt x (radius_pos n)
  exact ⟨k, by simpa only [dist_comm] using hk⟩

private noncomputable def centerIndex (n : ℕ) (x : PDE.Vec d) : ℕ := by
  classical
  exact Nat.find (exists_center n x)

private theorem measurable_centerIndex (n : ℕ) : Measurable (centerIndex (d := d) n) := by
  classical
  unfold centerIndex
  exact measurable_find (exists_center n) fun k =>
    measurableSet_lt ((continuous_id.dist continuous_const).measurable) measurable_const

private theorem dist_center_lt (n : ℕ) (x : PDE.Vec d) :
    dist x (denseSeq (PDE.Vec d) (centerIndex n x)) < radius n := by
  classical
  unfold centerIndex
  exact Nat.find_spec (exists_center n x)

private noncomputable def ballDatum (hU : MeasurableSet U) (n k : ℕ) : BoundedBorel U :=
  ⟨closedBall (denseSeq (PDE.Vec d) k) (radius n) ∩ U,
    measurableSet_closedBall.inter hU, isBounded_closedBall.subset inter_subset_left, inter_subset_right⟩

private noncomputable def averageDatum (hU : MeasurableSet U) (n : ℕ)
    (p : (BoundedBorel U → ℝ) × ℕ) : ℝ :=
  (volume.real (ballDatum hU n p.2).1)⁻¹ * p.1 (ballDatum hU n p.2)

private theorem measurable_averageDatum (hU : MeasurableSet U) (n : ℕ) :
    Measurable (averageDatum hU n) := by
  apply measurable_from_prod_countable_left
  intro k
  unfold averageDatum
  dsimp only
  exact (measurable_pi_apply (ballDatum hU n k)).const_mul _

private noncomputable def sample (hU : MeasurableSet U) (n : ℕ)
    (z : (BoundedBorel U → ℝ) × PDE.Vec d) : ℝ :=
  averageDatum hU n (z.1, centerIndex n z.2)

private theorem measurable_sample (hU : MeasurableSet U) (n : ℕ) :
    Measurable (sample hU n) :=
  (measurable_averageDatum hU n).comp
    (measurable_fst.prodMk ((measurable_centerIndex n).comp measurable_snd))

/-- The limit of the sampled averages, with the total real limsup convention. -/
noncomputable def recoverScalar (hU : MeasurableSet U) (s : BoundedBorel U → ℝ)
    (x : PDE.Vec d) : ℝ :=
  limsup (fun n => sample hU n (s, x)) atTop

theorem measurable_recoverScalar (hU : MeasurableSet U) :
    Measurable fun z : (BoundedBorel U → ℝ) × PDE.Vec d => recoverScalar hU z.1 z.2 :=
  Measurable.limsup (measurable_sample hU)

private theorem eventually_ball_subset (hU : IsOpen U) {x : PDE.Vec d} (hx : x ∈ U) :
    ∀ᶠ n in atTop, closedBall (denseSeq (PDE.Vec d) (centerIndex n x)) (radius n) ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  have hr : Tendsto radius atTop (𝓝 0) := tendsto_radius.mono_right nhdsWithin_le_nhds
  filter_upwards [hr.eventually_lt_const (show 0 < ε / 2 by positivity)] with n hn y hy
  apply hsub
  rw [mem_ball]
  have hd := dist_center_lt n x
  have h := dist_triangle y (denseSeq (PDE.Vec d) (centerIndex n x)) x
  rw [dist_comm (denseSeq (PDE.Vec d) (centerIndex n x)) x] at h
  have hy' := mem_closedBall.1 hy
  linarith only [hn, hd, h, hy']

/-- Integrals over bounded Borel subsets of an open set recover every integrable datum
on that set, up to almost-everywhere equality. -/
theorem recoverScalar_integrals_ae (hU : IsOpen U) {f : PDE.Vec d → ℝ}
    (hf : IntegrableOn f U) :
    recoverScalar hU.measurableSet (fun E => ∫ x in E.1, f x)
      =ᵐ[volume.restrict U] f := by
  have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average volume
    (hf.integrable_indicator hU.measurableSet).locallyIntegrable 1
  filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae hdiff] with x hx hd
  have hl := hd (fun n => denseSeq (PDE.Vec d) (centerIndex n x)) radius tendsto_radius
    (Eventually.of_forall fun n => by
      rw [one_mul, mem_closedBall]
      exact (dist_center_lt n x).le)
  rw [indicator_of_mem hx] at hl
  unfold recoverScalar
  apply Tendsto.limsup_eq
  refine hl.congr' ?_
  filter_upwards [eventually_ball_subset hU hx] with n hn
  simp only [sample, averageDatum, ballDatum, inter_eq_left.2 hn, setAverage_eq, smul_eq_mul]
  rw [setIntegral_indicator hU.measurableSet, inter_eq_left.2 hn]

end IsotropicDrift.Foundations
