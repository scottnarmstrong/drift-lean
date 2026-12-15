/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ReflectedAverages
public import IsotropicDrift.Foundations.Extension.WhitneyInterpolation
public import IsotropicDrift.Foundations.Extension.PowerMaximal

/-!
# Reflected interpolation for an obstacle component

Section 4 of an earlier version. Use the arithmetic mean on each reflected
interior cube. Large exterior cubes have coefficient zero, as in the
inhomogeneous first-order Jones extension. At a component wall the active
averages reduce to the common value for continuous data.
-/

public section

open MeasureTheory Set Metric PDE PDE.Gehring
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}
  (WI : WhitneyCover V 4) (WE : WhitneyCover (closure V)ᶜ 4) (b : ℝ)
  (R : {i : WE.ι // 24 * WE.side i ≤ b} → WI.ι)

/-- Use a reflected mean for small cells, and zero at scales above the
component cutoff scale. -/
@[expose] noncomputable def reflectedCoefficient (u : Vec d → ℝ) (i : WE.ι) : ℝ := by
  classical
  exact if hi : 24 * WE.side i ≤ b then integralAverage (WI.cube (R ⟨i, hi⟩)) u else 0

/-- The first-order Jones value representative, with unchanged values on
the component and its boundary. -/
@[expose] noncomputable def reflectedExtend (u : Vec d → ℝ) (x : Vec d) : ℝ := by
  classical
  exact if x ∈ closure V then u x else
    whitneyInterpolate WE (reflectedCoefficient WI WE b R u) x

/-- The reflected interpolant fixes the values on the closed component. -/
theorem reflectedExtend_eq {u : Vec d → ℝ} {x : Vec d} (hx : x ∈ closure V) :
    reflectedExtend WI WE b R u x = u x :=
  ite_eq_left hx

/-- Pointwise closeness to a constant bounds the deviation of the average. -/
theorem abs_average_sub_le_of_bound {S : Set (Vec d)} {u : Vec d → ℝ} {a L : ℝ}
    (hS : MeasurableSet S) (hSpos : 0 < (volume S).toReal)
    (hu : IntegrableOn u S) (h : ∀ y ∈ S, |u y - a| ≤ L) :
    |integralAverage S u - a| ≤ L := by
  have hfin : volume S ≠ ⊤ := fun he => by
    rw [he, ENNReal.toReal_top] at hSpos
    exact hSpos.ne' rfl
  have hs : IntegrableOn (fun y => |u y - a|) S := by
    change Integrable _ (volume.restrict S)
    simpa only [Pi.sub_def] using
      (hu.sub (integrableOn_const (C := a) hfin)).abs
  refine (abs_average_sub_le hSpos hu a).trans ?_
  have hv := setIntegral_mono_on hs (integrableOn_const (C := L) hfin) hS h
  rw [setIntegral_const, smul_eq_mul] at hv
  change (∫ y in S, |u y - a|) ≤ (volume S).toReal * L at hv
  refine (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hSpos.le)).trans_eq ?_
  rw [← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul]

/-- For continuous ambient data the Whitney fill has the original value at
every component wall. The argument uses only the reflected cubes' upper
size and distance bounds. -/
theorem continuousAt_reflectedExtend_of_mem_closure (hb : 0 < b)
    (hne : V.Nonempty) {x : Vec d} (hx : x ∈ closure V) {u : Vec d → ℝ}
    (hu : Continuous u)
    (href : ∀ i, WI.side (R i) ≤ 4 * WE.side i.1 ∧
      dist (WE.center i.1) (WI.center (R i)) ≤ 13 * WE.side i.1) :
    ContinuousAt (reflectedExtend WI WE b R u) x := by
  have hE : IsOpen (closure V)ᶜ := isClosed_closure.isOpen_compl
  have hEn : ((closure V)ᶜ)ᶜ.Nonempty := by rw [compl_compl]; exact hne.closure
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.continuousAt_iff.mp hu.continuousAt (ε / 2) (by positivity)
  refine ⟨min (δ / 7) (b / 8), lt_min (by positivity) (by positivity), fun y hy => ?_⟩
  have hyδ := hy.trans_le (min_le_left _ _)
  have hyb := hy.trans_le (min_le_right _ _)
  rw [reflectedExtend_eq WI WE b R hx]
  by_cases hyV : y ∈ closure V
  · rw [reflectedExtend_eq WI WE b R hyV]
    exact (huc (by linarith)).trans (by linarith)
  · have hyE : y ∈ (closure V)ᶜ := hyV
    rw [reflectedExtend, ite_eq_right hyV, Real.dist_eq]
    have hbound := abs_whitneyInterpolate_sub_le WE hE hEn
      (reflectedCoefficient WI WE b R u) hyE (b := u x) (L := ε / 2) ?_
    · exact hbound.trans_lt (by linarith)
    · intro i hi
      have hsi := WE.side_pos i
      have hdepth := (whitney_depth_of_dist_center_le (by norm_num) WE hEn i hi.le).1
      rw [compl_compl] at hdepth
      have hd := (hdepth.trans (infDist_le_dist_of_mem (x := y) hx))
      have hiSmall : 24 * WE.side i ≤ b := by linarith
      let j := R ⟨i, hiSmall⟩
      have hR := href ⟨i, hiSmall⟩
      have hnear (z : Vec d) (hz : z ∈ WI.cube j) : dist z x < δ := by
        have h1 := dist_whitney_center_le WI j hz
        have h2 := (dist_comm (WI.center j) (WE.center i)).trans_le hR.2
        have h3 := (dist_comm (WE.center i) y).trans_le hi.le
        have h4 := dist_triangle z (WI.center j) x
        have h5 := dist_triangle (WI.center j) (WE.center i) x
        have h6 := dist_triangle (WE.center i) y x
        have hrad : WI.side j ≤ 4 * WE.side i := hR.1
        dsimp only [j] at *
        linarith only [h1, h2, h3, h4, h5, h6, hrad, hd, hyδ, hδ]
      have hvol : 0 < (volume (WI.cube j)).toReal := by
        rw [whitney_cube_eq_ball, volume_ball_toReal _ (half_pos (WI.side_pos j))]
        exact pow_pos (mul_pos (by norm_num) (half_pos (WI.side_pos j))) _
      have hint : IntegrableOn u (WI.cube j) := by
        rw [whitney_cube_eq_ball]
        exact (hu.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
          ball_subset_closedBall
      rw [reflectedCoefficient, dite_eq_left hiSmall]
      apply abs_average_sub_le_of_bound (WI.measurableSet_cube j) hvol hint
      intro z hz
      rw [← Real.dist_eq]
      exact (huc (hnear z hz)).le

end IsotropicDrift.Foundations.Extension
