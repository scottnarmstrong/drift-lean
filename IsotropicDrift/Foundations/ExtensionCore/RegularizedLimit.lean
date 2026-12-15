/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.RegularizedAverage
public import PDEFoundation.Measure.BallMaximalStrongNorm
import Mathlib.MeasureTheory.Covering.DensityTheorem
import PDEFoundation.Measure.BallMaximalAverage

/-!
# Almost-everywhere convergence of the regularized extension

At positive depth the regularized extension eventually agrees exactly with
the kernel formula in Section 8. On the exterior the difference from the datum
tends to zero at Lebesgue points.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ} {Bs : Set (Label d)}

private theorem regularized_integrable {E : Set (Vec d)} {u : Vec d → ℝ} {p : ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volumeOn E)) (hp : 1 ≤ p)
    {x : Vec d} {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn u (euclideanBall x (4 * regularizedDepth E ε x) ∩ E) := by
  have hR : 0 < 4 * regularizedDepth E ε x := mul_pos (by norm_num) (hε.trans_le (le_max_right _ _))
  have : IsFiniteMeasure (volumeOn (euclideanBall x (4 * regularizedDepth E ε x) ∩ E)) :=
    isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top (volume_euclideanBall_ne_top x hR.le) (measure_mono inter_subset_left))
  exact (hu.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).integrable
    (ENNReal.one_le_ofReal.mpr hp)

/-- Locally Lipschitz regularized averages give measurable representatives,
for arbitrary a.e. measurable input representatives on the exterior. -/
theorem regularizedAverage_locally_lipschitz {E : Set (Vec d)} {u : Vec d → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hu : MemLp u (ENNReal.ofReal p) (volumeOn E))
    (hne : E.Nonempty) (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal) (x : Vec d) :
    ∃ δ > 0, ∃ K : ℝ≥0, LipschitzOnWith K (regularizedAverage E ε u) (ball x δ) := by
  obtain ⟨_, ⟨L, hL⟩, _, _, _⟩ := cutoff_properties d
  obtain ⟨δ, hδ, hl⟩ := regularizedAverage_lipschitz hne hE hε hθ hdens 0
    (regularized_integrable (x := x) hu hp hε) hL
  exact ⟨δ, hδ, _, hl⟩

/-- One maximal function dominates the values of all regularized averages. -/
theorem regularizedAverage_value_le {E : Set (Vec d)} {u : Vec d → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hu : MemLp u (ENNReal.ofReal p) (volumeOn E))
    (hne : E.Nonempty) (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal) (x : Vec d) :
    ‖regularizedAverage E ε u x‖ₑ ≤ ENNReal.ofReal ((8 : ℝ) ^ d / θ) *
      uncenteredBallMaximal (E.indicator u) x := by
  let r := 4 * regularizedDepth E ε x
  let B := euclideanBall x r
  let v := volume B
  let g := E.indicator u
  have hr : 0 < r := mul_pos (by norm_num) (hε.trans_le (le_max_right _ _))
  have hv : 0 < v.toReal := volume_euclideanBall_toReal_pos x hr
  have hvt : v ≠ ⊤ := volume_euclideanBall_ne_top x hr.le
  have huI := regularized_integrable (x := x) hu hp hε
  have h := regularizedAverage_abs_sub_le hne hE hε hθ hdens 0 huI
  simp only [sub_zero] at h
  have hI : ENNReal.ofReal (∫ y in B ∩ E, |u y|) = ∫⁻ y in B, ENNReal.ofReal |g y| := by
    rw [ofReal_integral_eq_lintegral_ofReal huI.abs (Eventually.of_forall fun _ => abs_nonneg _),
      inter_comm, ← Measure.restrict_restrict hE, ← lintegral_indicator hE]
    apply setLIntegral_congr_fun (isOpen_euclideanBall _ _).measurableSet
    intro y _
    change E.indicator (fun z => ENNReal.ofReal |u z|) y = ENNReal.ofReal |g y|
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy, show g y = u y from indicator_of_mem hy _]
    · rw [indicator_of_notMem hy, show g y = 0 from indicator_of_notMem hy _, abs_zero, ENNReal.ofReal_zero]
  have hx : x ∈ B := by
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr
  rw [Real.enorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),
    ENNReal.ofReal_inv_of_pos hv, ENNReal.ofReal_toReal hvt, hI]
  exact mul_le_mul_right (lintegralAverage_le_uncenteredBallMaximal g hr hx) _

private theorem volume_closedBall_ratio (x : Vec d) {r : ℝ} (hr : 0 < r) :
    ((volume (euclideanBall x r)).toReal)⁻¹ * (volume (closedBall x r)).toReal =
      (2 : ℝ) ^ d / (volume (euclideanBall (0 : Vec d) 1)).toReal := by
  rw [volume_euclideanBall_eq_unit_mul_of_pos x hr,
    Real.volume_pi_closedBall x hr.le, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), mul_pow]
  field_simp [show (r ^ d : ℝ) ≠ 0 by positivity, (volume_euclideanBall_toReal_pos (0 : Vec d) one_pos).ne']

/-- The regularized value converges to the value in the kernel extension at
almost every point, along any positive sequence of radii tending to zero. -/
theorem regularizedAverage_tendsto_ae {p : ℝ} (hp : 1 ≤ p) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volumeOn (obstacleSet Bs)ᶜ))
    (hne : (obstacleSet Bs)ᶜ.Nonempty) (hwall : volume (frontier (obstacleSet Bs)) = 0)
    {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ (obstacleSet Bs)ᶜ, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      Tendsto (fun n => regularizedAverage (obstacleSet Bs)ᶜ (ε n) u x) atTop
        (𝓝 (extend Bs u x)) := by
  let K := obstacleSet Bs
  let E := Kᶜ
  let g := E.indicator u
  have hE : MeasurableSet E := isClosed_closure.measurableSet.compl
  have hK : IsClosed K := isClosed_closure
  have hg : MemLp g (ENNReal.ofReal p) volume := (memLp_indicator_iff_restrict hE).2 hu
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hLeb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (volume : Measure (Vec d)) (hg.locallyIntegrable hp₁) 1
  filter_upwards [hLeb, compl_mem_ae_iff.mpr hwall] with x hx hxf
  by_cases hxE : x ∈ E
  · rw [extend_eq Bs u hxE]
    let R (n : ℕ) := 4 * ε n
    have hr (n : ℕ) : 0 < R n := mul_pos (by norm_num) (hε n)
    have hR0 : Tendsto R atTop (𝓝 0) := by
      simpa only [R, mul_zero] using tendsto_const_nhds.mul hεlim
    have hR : Tendsto R atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨hR0, Eventually.of_forall hr⟩
    have hAvg := hx (fun _ : ℕ => x) R hR
      (Eventually.of_forall fun n => mem_closedBall_self (by simpa only [one_mul] using (hr n).le))
    have hs (n : ℕ) :
        |regularizedAverage E (ε n) u x - u x| ≤
          (((8 : ℝ) ^ d / θ) * ((2 : ℝ) ^ d /
            (volume (euclideanBall (0 : Vec d) 1)).toReal)) *
            (⨍ y in closedBall x (R n), ‖g y - g x‖ ∂volume) := by
      have hdepth : regularizedDepth E (ε n) x = ε n := by
        rw [regularizedDepth, exteriorDepth_eq_zero_of_mem_closure hne (subset_closure hxE),
          max_eq_right (hε n).le]
      let B := euclideanBall x (R n)
      let S := closedBall x (R n)
      have hS : MeasurableSet S := measurableSet_closedBall
      have hfin : volume S ≠ ⊤ := (isCompact_closedBall x (R n)).measure_ne_top
      let : IsFiniteMeasure (volumeOn S) := isFiniteMeasure_restrict.mpr hfin
      have hsub : B ∩ E ⊆ S := inter_subset_left.trans
        ((euclideanBall_subset_supBall (hr n)).trans ball_subset_closedBall)
      have hgi : IntegrableOn (fun y => ‖g y - g x‖) S :=
        (((hg.mono_measure Measure.restrict_le_self).integrable hp₁).sub (integrable_const _)).norm
      have hmono := setIntegral_mono_set hgi (Eventually.of_forall fun _ => norm_nonneg _) hsub.eventuallySubset
      have heq : (∫ y in B ∩ E, |u y - u x|) = ∫ y in B ∩ E, ‖g y - g x‖ := by
        apply setIntegral_congr_fun ((isOpen_euclideanBall _ _).measurableSet.inter hE)
        intro y hy
        change |u y - u x| = ‖g y - g x‖
        rw [Real.norm_eq_abs, show g y = u y from indicator_of_mem hy.2 _,
          show g x = u x from indicator_of_mem hxE _]
      have hs := regularizedAverage_abs_sub_le hne hE (hε n) hθ hdens (u x)
        (regularized_integrable (x := x) hu hp (hε n))
      dsimp only at hs
      rw [hdepth, heq] at hs
      refine (hs.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmono (by positivity)) (by positivity))).trans_eq ?_
      have hpos : (volume S).toReal ≠ 0 := by
        apply ne_of_gt
        exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (volume_euclideanBall_pos x (hr n))
          (measure_mono ((euclideanBall_subset_supBall (hr n)).trans ball_subset_closedBall)))) hfin
      rw [average_eq, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
      change (8 : ℝ) ^ d / θ * ((volume B).toReal⁻¹ * ∫ y in S, ‖g y - g x‖) = _
      rw [← volume_closedBall_ratio x (hr n)]
      change _ = (8 : ℝ) ^ d / θ * ((volume B).toReal⁻¹ * (volume S).toReal) *
        ((volume S).toReal⁻¹ * ∫ y in S, ‖g y - g x‖)
      field_simp
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    let C := ((8 : ℝ) ^ d / θ) * ((2 : ℝ) ^ d / (volume (euclideanBall (0 : Vec d) 1)).toReal)
    have ht := (tendsto_const_nhds (x := C)).mul hAvg
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => abs_nonneg _) hs
  · have hxi : x ∈ interior K := by
      by_contra hn
      exact hxf ⟨hK.closure_eq ▸ (notMem_compl_iff.mp hxE), hn⟩
    have hxc : x ∉ closure E := by simpa only [E, closure_compl, notMem_compl_iff] using hxi
    have ht := exteriorDepth_pos hne hxc
    have hsmall := hεlim.eventually (Iio_mem_nhds ht)
    apply tendsto_const_nhds.congr'
    filter_upwards [hsmall] with n hn
    symm
    rw [extend, exteriorFill, ite_eq_right hxc, regularizedAverage]
    simp only [radiusWeight, exteriorWeight, regularizedDepth, max_eq_left hn.le, exteriorMass]

end IsotropicDrift.Foundations.ExtensionCore

end
