/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Inequalities.ConvexPoincare
public import PDEFoundation.Sobolev.W1p.Mean
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
public import PDEFoundation.Measure.CubeVolume
public import PDEFoundation.Measure.AxisBoxVolume

/-!
# Comparison of cube averages for interior chains

Section 4 of an earlier version and the Jones component estimate. The (L^1)
cube Poincaré inequality controls the oscillation of each average. An
overlap of positive volume then controls the difference of two averages.
-/

public section

open MeasureTheory Set Metric PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

/-- Sup-metric balls can be passed to EllipticRegularityLean's axis-cube Poincaré inequality. -/
theorem ball_eq_axisCube (z : Vec d) {r : ℝ} (hr : 0 < r) :
    ball z r = axisCube (fun i => z i - r) (2 * r) := by
  ext x
  rw [mem_ball, dist_pi_lt_iff hr]
  constructor
  · intro h i _
    have hi := h i
    rw [Real.dist_eq, abs_lt] at hi
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · intro h i
    have hi := h i (mem_univ i)
    change z i - r < x i ∧ x i < z i - r + 2 * r at hi
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- Explicit volume of a positive-radius ball in the axis-cube metric. -/
theorem volume_ball_toReal (z : Vec d) {r : ℝ} (hr : 0 < r) :
    (volume (ball z r)).toReal = (2 * r) ^ d := by
  rw [ball_eq_axisCube z hr]
  exact volume_axisCube_toReal _ (by positivity)

/-- The real integral of the absolute value is the unnormalized L¹ seminorm. -/
theorem ofReal_integral_abs_eq_eLpNorm_one {S : Set (Vec d)} {f : Vec d → ℝ}
    (hf : IntegrableOn f S) :
    ENNReal.ofReal (∫ x in S, |f x|) = eLpNorm f 1 (volumeOn S) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.abs
    (Filter.Eventually.of_forall (fun x => abs_nonneg (f x))),
    eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  simp only [Real.enorm_eq_ofReal_abs]

/-- Unnormalized (L^1) Poincaré on a sup ball contained in the Sobolev domain. -/
theorem integral_abs_sub_average_le_cube {z : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : ball z r ⊆ V) (u : W1pFunction V 1) :
    ∫ x in ball z r, |u.toFun x - integralAverage (ball z r) u.toFun| ≤
      ((2 : ℝ) ^ d * (Real.sqrt (d : ℝ) * (2 * r))) *
        ∫ x in ball z r, vecEuclideanNorm (u.grad x) := by
  rw [ball_eq_axisCube z hr] at hsub ⊢
  let a := fun i => z i - r
  let L := 2 * r
  let B := axisCube a L
  have hL : 0 < L := by dsimp [L]; positivity
  have hBfin := volume_axisCube_ne_top a L
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr hBfin
  let w := u.restrict (isOpen_axisCube a L) hsub
  let m := w.subAverage
  have hMean := w.meanZeroOn_subAverage (volume_axisCube_pos a hL) hBfin.lt_top
  have hP := meanZeroPoincare_on_axisCube_unnormalized (p := 1) le_rfl a hL
  rw [ENNReal.ofReal_one] at hP
  have hP' := hP m hMean
  change eLpNorm m.toFun 1 (volumeOn B) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt (d : ℝ) * L)) *
        eLpNorm (fun x => vecEuclideanNorm (m.grad x)) 1 (volumeOn B) at hP'
  have hm : IntegrableOn m.toFun B := memLp_one_iff_integrable.mp m.memLp
  have hg : IntegrableOn (fun x => vecEuclideanNorm (m.grad x)) B :=
    memLp_one_iff_integrable.mp m.gradMemLp.memLp_vecEuclideanNorm
  rw [← ofReal_integral_abs_eq_eLpNorm_one hm, ← ofReal_integral_abs_eq_eLpNorm_one hg,
    ← ENNReal.ofReal_mul (by positivity)] at hP'
  have hp : 0 ≤ ((2 : ℝ) ^ d * (Real.sqrt (d : ℝ) * L)) *
      ∫ x in B, |vecEuclideanNorm (m.grad x)| := mul_nonneg (by positivity)
      (integral_nonneg fun _ => abs_nonneg _)
  have hreal := (ENNReal.ofReal_le_ofReal_iff hp).mp hP'
  simpa only [m, w, B, a, L, W1pFunction.subAverage_apply, W1pFunction.subAverage_grad,
    W1pFunction.restrict, abs_of_nonneg (vecEuclideanNorm_nonneg _)] using hreal

/-- The difference between a set average and a constant is bounded by the
average of the absolute deviation on that set. -/
theorem abs_average_sub_le {S : Set (Vec d)} {u : Vec d → ℝ}
    (hS : 0 < (volume S).toReal) (hu : IntegrableOn u S) (a : ℝ) :
    |integralAverage S u - a| ≤ (volume S).toReal⁻¹ * ∫ x in S, |u x - a| := by
  have hf := integrableOn_const (C := a) (fun h => by rw [h, ENNReal.toReal_top] at hS; exact hS.ne' rfl)
  have he : integralAverage S u - a = (volume S).toReal⁻¹ * ∫ x in S, (u x - a) := by
    rw [integralAverage, integral_sub hu hf, integral_const, measureReal_def,
      Measure.restrict_apply_univ, smul_eq_mul]
    field_simp
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr hS)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hS.le)

/-- Two means are compared by integrating their deviations over any shared
subset of positive measure. This is the telescoping step for interior chains. -/
theorem abs_average_sub_average_le {S T D : Set (Vec d)} {u : Vec d → ℝ}
    (hD : 0 < (volume D).toReal) (hDS : D ⊆ S) (hDT : D ⊆ T)
    (hS : volume S ≠ ⊤) (hT : volume T ≠ ⊤)
    (huS : IntegrableOn u S) (huT : IntegrableOn u T) :
    |integralAverage S u - integralAverage T u| ≤
      (volume D).toReal⁻¹ *
        ((∫ x in S, |u x - integralAverage S u|) +
          ∫ x in T, |u x - integralAverage T u|) := by
  have h0 : IntegrableOn u D := huS.mono_set hDS
  have havS := abs_average_sub_le hD h0 (integralAverage S u)
  have havT := abs_average_sub_le hD h0 (integralAverage T u)
  have hIS : IntegrableOn (fun x => |u x - integralAverage S u|) S := by
    change Integrable _ (volume.restrict S)
    simpa only [Pi.sub_def] using (huS.sub (integrableOn_const (C := integralAverage S u) hS)).abs
  have hIT : IntegrableOn (fun x => |u x - integralAverage T u|) T := by
    change Integrable _ (volume.restrict T)
    simpa only [Pi.sub_def] using (huT.sub (integrableOn_const (C := integralAverage T u) hT)).abs
  calc
    _ ≤ |integralAverage D u - integralAverage S u| +
        |integralAverage D u - integralAverage T u| := by
      simpa only [abs_sub_comm (integralAverage D u) (integralAverage S u)] using
        abs_sub_le (integralAverage S u) (integralAverage D u) (integralAverage T u)
    _ ≤ _ := by
      rw [mul_add]
      apply add_le_add
      · exact havS.trans (mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hIS (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
            hDS.eventuallySubset) (inv_nonneg.mpr hD.le))
      · exact havT.trans (mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hIT (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
            hDT.eventuallySubset) (inv_nonneg.mpr hD.le))

/-- Poincaré comparison of cube averages, with the cost of the shared cube
given by the reciprocal of its volume. -/
theorem abs_average_sub_average_le_overlapping_cubes {a b c : Vec d} {r s t : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (ha : ball a r ⊆ V) (hb : ball b s ⊆ V)
    (hca : ball c t ⊆ ball a r) (hcb : ball c t ⊆ ball b s)
    (u : W1pFunction V 1) :
    |integralAverage (ball a r) u.toFun - integralAverage (ball b s) u.toFun| ≤
      ((2 * t) ^ d)⁻¹ * (((2 : ℝ) ^ d * (Real.sqrt (d : ℝ) * (2 * r))) *
          ∫ x in ball a r, vecEuclideanNorm (u.grad x)) +
        ((2 * t) ^ d)⁻¹ * (((2 : ℝ) ^ d * (Real.sqrt (d : ℝ) * (2 * s))) *
          ∫ x in ball b s, vecEuclideanNorm (u.grad x)) := by
  have hvol := volume_ball_toReal c ht
  have hint : IntegrableOn u.toFun V := memLp_one_iff_integrable.mp u.memLp
  have h := abs_average_sub_average_le
    (show 0 < (volume (ball c t)).toReal by rw [hvol]; positivity) hca hcb
    (ne_top_of_le_ne_top (isCompact_closedBall a r).measure_ne_top (measure_mono ball_subset_closedBall))
    (ne_top_of_le_ne_top (isCompact_closedBall b s).measure_ne_top (measure_mono ball_subset_closedBall))
    (hint.mono_set ha) (hint.mono_set hb)
  rw [hvol, mul_add] at h
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (integral_abs_sub_average_le_cube hr ha u) (by positivity))
    (mul_le_mul_of_nonneg_left (integral_abs_sub_average_le_cube hs hb u) (by positivity)))

end IsotropicDrift.Foundations.Extension
