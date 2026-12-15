/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ComponentInterpolation

/-!
# Pointwise value bound for the Jones construction

Section 4 of an earlier version. An interior reflected cube has volume comparable
to a round ball around the point of evaluation on the exterior. Hence all
its contributing coefficients are controlled by a single maximal function.
-/

public section

open MeasureTheory Set Metric PDE PDE.Gehring
open scoped ENNReal

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}
  (WI : WhitneyCover V 4) (WE : WhitneyCover (closure V)ᶜ 4) (b : ℝ)
  (R : {i : WE.ι // 24 * WE.side i ≤ b} → WI.ι)

/-- Uniform value constant in the maximal estimate for reflected interpolation. -/
@[expose] noncomputable def reflectedValueConstant (d : ℕ) (κ : ℝ) : ℝ :=
  (40 * Real.sqrt (d : ℝ) / (κ / 9)) ^ d * (volume (euclideanBall (0 : Vec d) 1)).toReal

/-- For any evaluation point near the exterior cube, the reflected mean is
bounded by the full-space ball maximal operator applied to the source data. -/
theorem enorm_reflectedCoefficient_le (hd : 0 < d) {κ : ℝ} (hκ : 0 < κ)
    (href : ∀ i, κ / 9 * WE.side i.1 ≤ WI.side (R i) ∧ WI.side (R i) ≤ 4 * WE.side i.1 ∧
      dist (WE.center i.1) (WI.center (R i)) ≤ 13 * WE.side i.1)
    {u : Vec d → ℝ} (hu : IntegrableOn u V) (i : WE.ι) {x : Vec d}
    (hx : dist x (WE.center i) ≤ 17 * WE.side i) :
    ‖reflectedCoefficient WI WE b R u i‖ₑ ≤
      ENNReal.ofReal (reflectedValueConstant d κ) * uncenteredBallMaximal (V.indicator u) x := by
  classical
  by_cases hi : 24 * WE.side i ≤ b
  · let j := R ⟨i, hi⟩
    let Q := WI.cube j
    let s := WE.side i
    let D := Real.sqrt (d : ℝ)
    let r := 40 * D * s
    let B := euclideanBall x r
    have hs : 0 < s := WE.side_pos i
    have hD : 0 < D := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hd)
    have hr : 0 < r := by dsimp [r]; positivity
    have hj := href ⟨i, hi⟩
    have hQsub : Q ⊆ V := WI.cube_subset (by norm_num) j
    have hB (z : Vec d) (hz : z ∈ Q) : z ∈ B := by
      have h1 := dist_whitney_center_le WI j hz
      have h2 := (dist_comm (WI.center j) (WE.center i)).trans_le hj.2.2
      have h3 := (dist_comm (WE.center i) x).trans_le hx
      have hdist : dist z x ≤ 32 * s := by
        have hab := dist_triangle z (WI.center j) x
        have hbc := dist_triangle (WI.center j) (WE.center i) x
        have hRup : WI.side j ≤ 4 * s := hj.2.1
        linarith only [h1, h2, h3, hab, hbc, hRup]
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr]
      have hN := vecEuclideanNorm_le_sqrt_natCast_mul_norm (z - x)
      rw [← dist_eq_norm] at hN
      refine hN.trans_lt ?_
      change D * dist z x < 40 * D * s
      nlinarith only [mul_le_mul_of_nonneg_left hdist hD.le, mul_pos hD hs]
    have hQvol : (volume Q).toReal = (WI.side j) ^ d := by
      rw [show Q = WI.cube j from rfl, whitney_cube_eq_ball, volume_ball_toReal _
        (half_pos (WI.side_pos j))]
      congr 1
      ring
    have hQpos : 0 < (volume Q).toReal := by rw [hQvol]; exact pow_pos (WI.side_pos j) _
    have hxB : x ∈ B := by
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hr
    have hJ : IntegrableOn u Q := hu.mono_set hQsub
    have haveAvg := abs_average_sub_le hQpos hJ 0
    simp only [sub_zero] at haveAvg
    have hmax := eLpNorm_restrict_le_powerBallMaximal hr (show (0 : ℝ) < 1 by norm_num) hxB
      (WI.measurableSet_cube j) hB hQsub hJ.aestronglyMeasurable
    simp only [ENNReal.ofReal_one, div_one, ENNReal.rpow_one, powerBallMaximal,
      Real.rpow_one, uncenteredBallMaximal, abs_abs] at hmax
    have hBfin := volume_euclideanBall_ne_top x hr.le
    have htranslate : (volume B).toReal = r ^ d * (volume (euclideanBall (0 : Vec d) 1)).toReal :=
      volume_euclideanBall_toReal_eq_unit_mul_of_pos x hr
    have hden : (κ / 9 * s) ^ d ≤ (volume Q).toReal := by
      rw [hQvol]
      exact pow_le_pow_left₀ (by positivity) hj.1 _
    have hratio : (volume Q).toReal⁻¹ * (volume B).toReal ≤ reflectedValueConstant d κ := by
      rw [inv_mul_eq_div]
      have hκs : 0 < κ / 9 * s := by positivity
      have hB₀ : 0 ≤ (volume B).toReal := ENNReal.toReal_nonneg
      refine (div_le_div_of_nonneg_left hB₀ (pow_pos hκs _) hden).trans_eq ?_
      rw [htranslate, reflectedValueConstant, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
        ← div_pow]
      have he : r / (κ / 9 * s) = 40 * D / (κ / 9) := by
        dsimp [r]
        exact mul_div_mul_right _ _ hs.ne'
      rw [he]
    rw [reflectedCoefficient, dite_eq_left hi, Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal haveAvg).trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hQpos.le), ofReal_integral_abs_eq_eLpNorm_one hJ]
    refine (mul_le_mul_right hmax _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_toReal hBfin, ← ENNReal.ofReal_mul (inv_nonneg.mpr hQpos.le)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hratio) _
  · rw [reflectedCoefficient, dite_eq_right hi, enorm_zero]
    exact bot_le

/-- The reflected interpolation is bounded pointwise on the exterior by the
maximal function of the data. -/
theorem enorm_reflectedExtend_le (hd : 0 < d) (hne : V.Nonempty) {κ : ℝ}
    (hκ : 0 < κ)
    (href : ∀ i, κ / 9 * WE.side i.1 ≤ WI.side (R i) ∧ WI.side (R i) ≤ 4 * WE.side i.1 ∧
      dist (WE.center i.1) (WI.center (R i)) ≤ 13 * WE.side i.1)
    {u : Vec d → ℝ} (hu : IntegrableOn u V) {x : Vec d} (hx : x ∉ closure V) :
    ‖reflectedExtend WI WE b R u x‖ₑ ≤
      ENNReal.ofReal (reflectedValueConstant d κ) * uncenteredBallMaximal (V.indicator u) x := by
  let C := ENNReal.ofReal (reflectedValueConstant d κ) * uncenteredBallMaximal (V.indicator u) x
  change _ ≤ C
  by_cases ht : C = ⊤
  · rw [ht]; exact le_top
  have hne' : ((closure V)ᶜ)ᶜ.Nonempty := by rw [compl_compl]; exact hne.closure
  have hv := abs_whitneyInterpolate_sub_le WE isClosed_closure.isOpen_compl hne'
    (reflectedCoefficient WI WE b R u) (show x ∈ (closure V)ᶜ from hx) (b := 0) (L := C.toReal)
    (fun i hi => by
      rw [sub_zero]
      have hcoef := enorm_reflectedCoefficient_le WI WE b R hd hκ href hu i
        (show dist x (WE.center i) ≤ 17 * WE.side i by linarith [hi, WE.side_pos i])
      simpa only [toReal_enorm, Real.norm_eq_abs] using ENNReal.toReal_mono ht hcoef)
  rw [reflectedExtend, ite_eq_right hx, Real.enorm_eq_ofReal_abs]
  rw [sub_zero] at hv
  exact (ENNReal.ofReal_le_ofReal hv).trans_eq (ENNReal.ofReal_toReal ht)

end IsotropicDrift.Foundations.Extension
