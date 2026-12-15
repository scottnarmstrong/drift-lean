/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.Maximal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PDEFoundation.PDE.HarmonicEnergySmooth
import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# Lebesgue differentiation for the centered maximal function

Ball averages are transported through PDEFoundation's Hilbert coordinate
dictionary, so the maximal function keeps its literal round-ball formula.
-/

public section

open Filter MeasureTheory Set PDE PDE.Trudinger
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Flattening

private theorem closedBall_restrict_eq_ball {d : ℕ}
    (z : HilbertVec d) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (HilbertVec d)).restrict (Metric.closedBall z r) =
      volume.restrict (Metric.ball z r) := by
  symm
  apply Measure.restrict_congr_set
  apply ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall _
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  rw [Measure.addHaar_closedBall _ _ hr.le, Measure.addHaar_ball_of_pos _ _ hr]

/-- A locally square-integrable magnitude is bounded a.e. by the centered
maximal function of that magnitude. -/
theorem ae_enorm_le_centeredBallMaximal {d : ℕ} {g : Vec d → ℝ}
    (hg : MemLp g 2 volume) : ∀ᵐ x ∂volume, ‖g x‖ₑ ≤ centeredBallMaximal g x := by
  let e : Vec d ≃L[ℝ] HilbertVec d := Internal.toHilbert
  let f : HilbertVec d → ℝ := fun z => |g (e.symm z)|
  have hf : MemLp f 2 volume := hg.norm.comp_measurePreserving Internal.measurePreserving_toHilbert_symm
  have hloc := hf.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hdiff := (Besicovitch.vitaliFamily (volume : Measure (HilbertVec d))).ae_tendsto_average hloc
  have hae : ∀ᵐ x ∂volume, Tendsto
      (fun r : ℝ => ⨍ z in Metric.closedBall (e x) r, f z)
      (𝓝[>] 0) (𝓝 (f (e x))) := by
    apply ae_of_ae_map (p := fun z => Tendsto
      (fun r : ℝ => ⨍ y in Metric.closedBall z r, f y) (𝓝[>] 0) (𝓝 (f z)))
      e.continuous.measurable.aemeasurable
    rw [Internal.measurePreserving_toHilbert.map_eq]
    exact hdiff.mono fun z hz => hz.comp (Besicovitch.tendsto_filterAt volume z)
  filter_upwards [hae] with x hx
  have hlim : Tendsto
      (fun r : ℝ => ENNReal.ofReal (⨍ z in Metric.closedBall (e x) r, f z))
      (𝓝[>] 0) (𝓝 ‖g x‖ₑ) := by
    simpa only [f, ContinuousLinearEquiv.symm_apply_apply, Real.enorm_eq_ofReal_abs] using
      ENNReal.tendsto_ofReal hx
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [closedBall_restrict_eq_ball (e x) hr', average_eq, measureReal_def,
    Measure.restrict_apply_univ, smul_eq_mul]
  rw [← integralAverage_euclideanBall_eq_hilbert (fun y => |g y|) x hr']
  have hi : IntegrableOn g (euclideanBall x r) :=
    hg.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) |>.integrableOn_isCompact
      (isCompact_euclideanClosedBall x hr'.le) |>.mono_set (euclideanBall_subset_euclideanClosedBall x r)
  rw [ofReal_integralAverage_abs_eq_lintegralAverage g hr' hi]
  unfold centeredBallMaximal
  exact le_iSup₂_of_le r hr' le_rfl

end IsotropicDrift.Foundations.Flattening
