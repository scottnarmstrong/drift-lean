/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Foundations.NewtonGreen.GreenGradient
import IsotropicDrift.Foundations.NewtonGreen.Fundamental

/-!
# `greenGrad` is the evaluation derivative of the ball Green function

Section 11. The formula `greenGrad c R x y` of `Construction/SubstepTest.lean` (Kelvin image
formula for `∇_y G(y, x)`) agrees, off the pole and inside the ball, with the library
`ballGreenDeriv c R j y x`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE Foundations.NewtonGreen

variable {d : ℕ}

private theorem construction_newtonKernel_eq' (x : Vec d) :
    newtonKernel d x = fundamental x := by
  rw [fundamental_eq_radial, newtonKernel, newtonConst]
  have hball : eBall (0 : Vec d) 1 = euclideanBall 0 1 := by
    ext y
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).symm
  rw [hball]
  simp only [div_eq_mul_inv, one_mul, mul_inv]
  ring

/-- Off the origin the coordinate of `newtonGrad` is minus the Newton kernel. -/
theorem newtonGrad_apply_eq (hd : 3 ≤ d) {v : Vec d} (hv : v ≠ 0) (j : Fin d) :
    newtonGrad d v j = -(PDE.newtonKernel v j) := by
  have hf : (newtonKernel d : Vec d → ℝ) = fundamental := funext construction_newtonKernel_eq'
  unfold newtonGrad
  rw [hf, (hasFDerivAt_fundamental hd hv).fderiv]
  simp [basisVec_apply]

private theorem ballGreenImage_center_const {c : Vec d} {R : ℝ} (y : Vec d) :
    ballGreenImage c R y c = ballGreenImage c R c c := by
  simp [ballGreenImage, kelvinDenominator, vecNormSq, vecDot]

private theorem rpow_scale_eq (hd : 3 ≤ d) {n R : ℝ} (hn : 0 < n) (hR : 0 < R) :
    (n ^ 2 / R ^ 2) ^ (1 - (d : ℝ) / 2) = (R / n) ^ (d - 2) := by
  have ht : 0 < R / n := div_pos hR hn
  have h : n ^ 2 / R ^ 2 = (R / n) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg ht.le, Real.rpow_two, div_pow, inv_div]
  rw [h, ← Real.rpow_mul ht.le, ← Real.rpow_natCast, Nat.cast_sub (by omega)]
  congr 1
  push_cast
  ring

/-- The Kelvin image formula `greenGrad` is the library evaluation derivative of the ball Green
function, off the pole and inside the ball (Section 11). -/
theorem greenGrad_apply_eq (hd : 3 ≤ d) {c x y : Vec d} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ euclideanBall c R) (hy : y ∈ euclideanBall c R) (hyx : y ≠ x) (j : Fin d) :
    greenGrad c R x y j = ballGreenDeriv c R j y x := by
  have hyc : y ∈ euclideanClosedBall c R := by
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy).le
  have himg := euclideanCoordDeriv_ballGreenImage hR hyc hx j
  unfold ballGreenDeriv
  rw [← himg]
  by_cases hxc : x = c
  · subst hxc
    have hz : euclideanCoordDeriv j (fun y' => ballGreenImage x R y' x) y = 0 := by
      have : (fun y' => ballGreenImage x R y' x) = fun _ => ballGreenImage x R x x :=
        funext ballGreenImage_center_const
      rw [this]
      simp [euclideanCoordDeriv]
    rw [hz, sub_zero]
    unfold greenGrad
    simp only [ite_true]
    rw [newtonGrad_apply_eq hd (sub_ne_zero.mpr hyx) j]
  · have hn : 0 < vecEuclideanNorm (x - c) := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxc)
    have hnR : vecEuclideanNorm (x - c) < R := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
    set q : Vec d := kelvinPole c R x with hq
    have hqnorm : R < vecEuclideanNorm (q - c) := by
      have : q - c = (R ^ 2 / vecNormSq (x - c)) • (x - c) := by rw [hq]; unfold kelvinPole; abel
      rw [this, vecEuclideanNorm_smul, ← vecEuclideanNorm_sq, abs_of_nonneg (by positivity)]
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      nlinarith [mul_pos (mul_pos hR hn) (sub_pos.mpr hnR)]
    have hyq : y - q ≠ 0 := by
      intro h
      have hyq' : y = q := sub_eq_zero.mp h
      have := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
      rw [hyq'] at this
      linarith
    have hfun : (fun y' => ballGreenImage c R y' x) =
        fun y' => (vecNormSq (x - c) / R ^ 2) ^ (1 - (d : ℝ) / 2) * fundamental (y' - q) :=
      funext fun y' => ballGreenImage_eq_kelvin hR hxc
    have hder : euclideanCoordDeriv j (fun y' => ballGreenImage c R y' x) y =
        (vecNormSq (x - c) / R ^ 2) ^ (1 - (d : ℝ) / 2) * -(PDE.newtonKernel (y - q) j) := by
      have h1 := ((hasFDerivAt_fundamental hd hyq).comp y
        ((hasFDerivAt_id y).sub_const q)).const_mul
          ((vecNormSq (x - c) / R ^ 2) ^ (1 - (d : ℝ) / 2))
      unfold euclideanCoordDeriv
      rw [hfun]
      have h1' : HasFDerivAt (fun y' => (vecNormSq (x - c) / R ^ 2) ^ (1 - (d : ℝ) / 2) *
          fundamental (y' - q)) _ y := h1
      rw [h1'.fderiv]
      simp [basisVec_apply]
    have hns := vecEuclideanNorm_sq (x - c)
    have hq' : q = c + (R ^ 2 / vecEuclideanNorm (x - c) ^ 2) • (x - c) := by
      rw [hns]; rfl
    rw [hder, ← hns, rpow_scale_eq hd hn hR]
    unfold greenGrad
    simp only [hxc, ite_false, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [newtonGrad_apply_eq hd (sub_ne_zero.mpr hyx) j, ← hq',
      newtonGrad_apply_eq hd hyq j]

end IsotropicDrift.Construction

end
