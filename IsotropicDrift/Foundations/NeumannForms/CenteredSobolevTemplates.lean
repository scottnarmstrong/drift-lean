/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.CenteredSobolevScale
public import IsotropicDrift.Foundations.Poincare.RoundAnnulus
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
import IsotropicDrift.Foundations.Poincare.AnnulusCover
import IsotropicDrift.Foundations.Poincare.ConnectedW1p
import IsotropicDrift.Foundations.Poincare.AnnularPoincare
import SobolevStatements.ConvexSobolevPoincare
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# Centered Sobolev–Poincaré on balls and round shells, `W^{1,r} → L^{r*}`

Section 8 (`p.clearing`, tools): for `1 < r < d` the centered estimate
`‖u - c‖_{𝕃^{r*}} ≤ C b ‖∇u‖_{𝕃^r}` on a ball or round shell of size `b` and fixed proportions.
The ball is the convex Sobolev–Poincaré inequality; a shell is the segment-cover estimate on the unit
template, transported by `CenteredSobolev.scale`.
-/

@[expose] public section

open MeasureTheory PDE Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.NeumannForms

variable {d : ℕ}

/-- The ball, from the convex Sobolev–Poincaré inequality (normalized norms, diameter `2R`). -/
theorem exists_centeredSobolev_euclideanBall (hd : 2 ≤ d) {r : ℝ} (hr : 1 < r) (hrd : r < d) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      CenteredSobolev (euclideanBall z R) (ENNReal.ofReal r)
        (ENNReal.ofReal (sobolevConjugate d r)) (ENNReal.ofReal R * K) := by
  obtain ⟨C, hC, h⟩ := exists_convexSobolevPoincare_constant d hd
  refine ⟨ENNReal.ofReal (2 * (C * (r * ((d : ℝ) - 1) / ((d : ℝ) - r)))), ENNReal.ofReal_ne_top,
    fun z R hR u => ?_⟩
  refine ⟨integralAverage (euclideanBall z R) u.toFun, ?_⟩
  have := h r hr.le hrd (euclideanBall z R) (2 * R) (isOpenBoundedConvexDomain_euclideanBall z hR)
    ⟨z, center_mem_euclideanBall z hR⟩ (hasEuclideanDiameterLE_euclideanBall z hR) u
  refine this.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hR.le]
  congr 2
  ring

/-- The unit shell `{a < |x| < b}`, from the segment-cover estimate. -/
theorem exists_centeredSobolev_roundAnnulus_zero (hd : 2 ≤ d) {a b r : ℝ} (ha : 0 < a) (hab : a < b)
    (hr : 1 < r) (hrd : r < d) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ CenteredSobolev (roundAnnulus (0 : Vec d) a b) (ENNReal.ofReal r)
      (ENNReal.ofReal (sobolevConjugate d r)) K := by
  classical
  let W := roundAnnulus (0 : Vec d) a b
  have hb0 : 0 < b := ha.trans hab
  have hW := isOpen_roundAnnulus (0 : Vec d) a b
  have hWfin := volume_roundAnnulus_lt_top (0 : Vec d) a hb0.le
  have hWpos := volume_roundAnnulus_pos (by omega : 0 < d) (0 : Vec d) ha.le hab
  obtain ⟨ι, hι, A, B, hcover, hA, hB, hseg⟩ := exists_segment_cover_roundAnnulus
    (d := d) ha hab
  have hBdata (i : ι) : MeasurableSet (B i) ∧ 0 < volume (B i) ∧ B i ⊆ W := by
    obtain ⟨c, e, he, heq, hsub⟩ := hB i
    rw [heq]
    exact ⟨measurableSet_euclideanBall _ _, volume_euclideanBall_pos c he, by rwa [← heq]⟩
  have hdiam : ∀ x ∈ W, ∀ y ∈ W, vecEuclideanNorm (x - y) ≤ 2 * b := by
    intro x hx y hy
    have hx' := (mem_roundAnnulus ha.le hb0).mp hx
    have hy' := (mem_roundAnnulus ha.le hb0).mp hy
    simp only [sub_zero] at hx' hy'
    calc
      vecEuclideanNorm (x - y) ≤ vecEuclideanNorm x + vecEuclideanNorm (-y) :=
        sub_eq_add_neg x y ▸ vecEuclideanNorm_add_le x (-y)
      _ ≤ 2 * b := by rw [vecEuclideanNorm_neg]; linarith [hx'.2, hy'.2]
  obtain ⟨C, hC, h⟩ := Poincare.exists_sobolev_poincare_w1p_of_segment_cover hd hr hrd hW
    (isPreconnected_roundAnnulus_zero (by omega) ha hab) hWpos hWfin A B hcover
    (fun i => (hA i).1) (fun i => (hA i).2) (fun i => (hBdata i).1)
    (fun i => (hBdata i).2.1) (fun i => (hBdata i).2.2) hseg
    (mul_pos (by norm_num) hb0) (fun x hx y hy => hdiam y hy x hx)
  have hvol0 : volume W ≠ 0 := hWpos.ne'
  have hvolT : volume W ≠ ∞ := hWfin.ne
  refine ⟨(volume W)⁻¹ ^ (1 / ENNReal.ofReal (sobolevConjugate d r)).toReal * C *
    (volume W) ^ (1 / ENNReal.ofReal r).toReal, ?_, fun u => ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ hC) ?_
    · exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr hvol0)
    · exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hvolT
  obtain ⟨c, hc⟩ := h u
  refine ⟨c, ?_⟩
  rw [eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hWfin]
  calc _ ≤ (volume W)⁻¹ ^ (1 / ENNReal.ofReal (sobolevConjugate d r)).toReal *
        (C * euclideanFieldELpNormOn W (ENNReal.ofReal r) u.grad) := by gcongr
    _ = _ := by
      rw [euclideanFieldELpNormOn_eq_volume_rpow_mul hWpos hWfin]
      ring

/-- The shell `{R a < |x - z| < R b}`: one constant for all `z` and `R`. -/
theorem exists_centeredSobolev_roundAnnulus (hd : 2 ≤ d) {a b r : ℝ} (ha : 0 < a) (hab : a < b)
    (hr : 1 < r) (hrd : r < d) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      CenteredSobolev (roundAnnulus z (R * a) (R * b)) (ENNReal.ofReal r)
        (ENNReal.ofReal (sobolevConjugate d r)) (ENNReal.ofReal R * K) := by
  obtain ⟨K, hK, h⟩ := exists_centeredSobolev_roundAnnulus_zero hd ha hab hr hrd
  refine ⟨K, hK, fun z R hR => ?_⟩
  have := h.scale z hR
  rwa [smul_roundAnnulus hR, smul_zero, translateSet_roundAnnulus, zero_add] at this

end IsotropicDrift.Foundations.NeumannForms
