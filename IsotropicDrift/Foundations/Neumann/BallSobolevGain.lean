/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import SobolevStatements.ConvexSobolevPoincare

/-!
# Gain of scalar integrability on balls

The Sobolev conjugate estimate is used both in the local bootstrap and
for the (5/2) exponent in the Neumann problem.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

/-- On a round ball, subcritical (W^{1,p}) membership implies
membership in (L^{dp/(d-p)}). -/
theorem W1pFunction.memLp_sobolevConjugate_on_ball
    (hd : 2 ≤ d) {z : Vec d} {R p : ℝ} (hR : 0 < R) (hp : 1 ≤ p) (hpd : p < d)
    (u : W1pFunction (euclideanBall z R) (ENNReal.ofReal p)) :
    MemLp u.toFun (ENNReal.ofReal (sobolevConjugate d p)) (volumeOn (euclideanBall z R)) := by
  let U := euclideanBall z R
  let q := ENNReal.ofReal (sobolevConjugate d p)
  have hCvx := isOpenBoundedConvexDomain_euclideanBall z hR
  let : IsFiniteMeasure (volumeOn U) := hCvx.isBoundedDomain.isFiniteMeasure_volumeOn
  have hvol := volume_euclideanBall_pos z hR
  have htop := hCvx.volume_lt_top
  obtain ⟨C, _, hC⟩ := exists_convexSobolevPoincare_constant d hd
  let m := integralAverage U u.toFun
  have hN := hC p hp hpd U (2 * R) hCvx ⟨z, center_mem_euclideanBall z hR⟩
    (hasEuclideanDiameterLE_euclideanBall z hR) u
  have hGrad : eLpMeanNormOn U (ENNReal.ofReal p)
      (fun x => vecEuclideanNorm (u.grad x)) < ∞ := by
    rw [eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn htop]
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.mpr hvol.ne')).lt_top
      u.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_lt_top
  have hNorm : eLpNormOn U q (fun x => u.toFun x - m) < ∞ := by
    rw [eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hvol htop]
    apply ENNReal.mul_lt_top
    · exact (ENNReal.rpow_ne_top_of_nonneg (by positivity) htop.ne).lt_top
    · change euclideanFieldELpMeanNormOn U (ENNReal.ofReal p) u.grad < ∞ at hGrad
      apply hN.trans_lt
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGrad
  have hm : MemLp (fun x => u.toFun x - m) q (volumeOn U) := memLp_iff.mpr hNorm
  have hadd := hm.add (memLp_const m)
  change MemLp (fun x => u.toFun x - m + m) q (volumeOn U) at hadd
  simpa only [sub_add_cancel] using hadd

/-- If (2le t) and (t<sle t+1/d), every (W^{1,t}) function on
a ball belongs to (L^s), even when (t) reaches the dimension. -/
theorem W1pFunction.memLp_of_small_gain_on_ball
    (hd : 2 ≤ d) {z : Vec d} {R t s : ℝ} (hR : 0 < R) (ht : 2 ≤ t) (hts : t ≤ s)
    (hst : s ≤ t + (1 : ℝ) / d)
    (u : W1pFunction (euclideanBall z R) (ENNReal.ofReal t)) :
    MemLp u.toFun (ENNReal.ofReal s) (volumeOn (euclideanBall z R)) := by
  let D : ℝ := d
  let p := D * s / (D + s)
  have hd₂ : 2 ≤ D := by
    change (2 : ℝ) ≤ (d : ℝ)
    exact_mod_cast hd
  have hs₂ := ht.trans hts
  have hDS : 0 < D + s := by linarith
  have hp : 1 ≤ p := by
    apply (le_div_iff₀ hDS).2
    nlinarith [mul_nonneg (show 0 ≤ D - 2 by linarith) (show 0 ≤ s - 2 by linarith)]
  have hpd : p < D := by
    apply (div_lt_iff₀ hDS).2
    nlinarith
  have hpt : p ≤ t := by
    apply (div_le_iff₀ hDS).2
    have hD : 0 < D := by linarith
    have hb : D * (s - t) ≤ 1 := by
      have he : s - t ≤ 1 / D := by dsimp [D] at *; linarith
      simpa only [mul_comm D] using (le_div_iff₀ hD).1 he
    nlinarith [mul_nonneg (show 0 ≤ t - 2 by linarith) (show 0 ≤ s - 2 by linarith)]
  let : IsFiniteMeasure (volumeOn (euclideanBall z R)) :=
    (isOpenBoundedConvexDomain_euclideanBall z hR).isBoundedDomain.isFiniteMeasure_volumeOn
  let v : W1pFunction (euclideanBall z R) (ENNReal.ofReal p) :=
    { toFun := u.toFun
      grad := u.grad
      memLp := u.memLp.mono_exponent (ENNReal.ofReal_le_ofReal hpt)
      gradMemLp := fun i => (u.gradMemLp i).mono_exponent (ENNReal.ofReal_le_ofReal hpt)
      hasWeakGradient := u.hasWeakGradient }
  have he : sobolevConjugate d p = s := by
    unfold sobolevConjugate
    change D * p / (D - p) = s
    apply (div_eq_iff (sub_pos.mpr hpd).ne').2
    dsimp [p]
    field_simp
    ring
  simpa only [he] using W1pFunction.memLp_sobolevConjugate_on_ball hd hR hp hpd v

end IsotropicDrift.Foundations.Neumann
