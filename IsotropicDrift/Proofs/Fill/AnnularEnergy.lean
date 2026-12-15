/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AnnularProjection
public import IsotropicDrift.Construction.KitNotation
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower
import Mathlib.Tactic.Linarith

/-!
# Energy estimates for the annular potential

The weak gradient projection is a contraction in the energy norm.
The centered scalar potential costs one factor of the physical radius.
-/

public section

open MeasureTheory PDE IsotropicDrift.Foundations.Neumann
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {A : Set (Vec d)}

/-- The weak Neumann gradient projection is an energy contraction. -/
theorem weakNeumann_flux_energy_le {u : H1Function A} {Y : Vec d → Vec d}
    (h : IsWeakSolution u 0 Y) :
    (∫ x in A, vecNormSq (u.grad x)) ≤ ∫ x in A, vecNormSq (Y x) := by
  let S := ∫ x in A, vecNormSq (u.grad x)
  let T := ∫ x in A, vecNormSq (Y x)
  have hS : 0 ≤ S := integral_nonneg fun x => vecNormSq_nonneg (u.grad x)
  have hT : 0 ≤ T := integral_nonneg fun x => vecNormSq_nonneg (Y x)
  have he : S = ∫ x in A, vecDot (Y x) (u.grad x) := by
    simpa only [S, vecNormSq, Pi.zero_apply, zero_mul, integral_zero, zero_add] using h.2.2 u
  have hc := abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul h.2.1 u.gradMemL2
  change |∫ x in A, vecDot (Y x) (u.grad x)| ≤ Real.sqrt T * Real.sqrt S at hc
  rw [← he, abs_of_nonneg hS] at hc
  change S ≤ T
  rcases eq_or_lt_of_le hS with hz | hp
  · rw [← hz]
    exact hT
  have hsq := Real.mul_self_sqrt hS
  have hle : Real.sqrt S ≤ Real.sqrt T := le_of_mul_le_mul_right
    (hsq.trans_le hc) (Real.sqrt_pos.mpr hp)
  exact (Real.sqrt_le_sqrt_iff hT).mp hle

/-- The scalar component of the mean-zero annular Neumann solve has the
uniform scaled (L^2) estimate of Section 8. -/
theorem annularFluxPotential_l2_bound (hd : 2 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {r : ℝ} (hr : 0 < r),
      ∀ {Y : Vec d → Vec d} (hY : GradMemLpOn (roundAnnulus z (r * a) (r * b)) 2 Y),
        let v := annularFluxPotential hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) hY
        eLpNorm v.toFun 2 (volumeOn (roundAnnulus z (r * a) (r * b))) ≤
          ENNReal.ofReal (C * r) * vecLpNorm 2 (roundAnnulus z (r * a) (r * b)) Y := by
  obtain ⟨P, hP, hp⟩ := exists_centered_poincare_on_scaled_roundAnnulus hd ha hab
  refine ⟨Real.sqrt P, Real.sqrt_nonneg _, ?_⟩
  intro z r hr Y hY
  dsimp only
  let A := roundAnnulus z (r * a) (r * b)
  let v := annularFluxPotential hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) hY
  have hs := annularFluxPotential_spec hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) hY
  have hc := hp z r hr v
  change (∫ x in A, (v x - integralAverage A v) ^ 2) ≤ P * r ^ 2 *
    ∫ x in A, vecNormSq (v.grad x) at hc
  rw [integralAverage_eq_zero_of_meanZeroOn hs.1] at hc
  simp only [sub_zero] at hc
  have hi : (∫ x in A, v x ^ 2) ≤ P * r ^ 2 * ∫ x in A, vecNormSq (Y x) :=
    hc.trans (mul_le_mul_of_nonneg_left (weakNeumann_flux_energy_le hs.2)
      (mul_nonneg hP (sq_nonneg r)))
  have hYnorm := hY.memLp_vecEuclideanNorm
  have hu₂ := toReal_eLpNorm_two_sq_eq_integral_sq v.memL2
  have hY₂ := toReal_eLpNorm_two_sq_eq_integral_sq hYnorm
  have hY₂' : (vecLpNorm 2 A Y).toReal ^ 2 = ∫ x in A, vecNormSq (Y x) := by
    simpa only [vecLpNorm, volumeOn, vecEuclideanNorm_sq] using hY₂
  change eLpNorm v.toFun 2 (volumeOn A) ≤ ENNReal.ofReal (Real.sqrt P * r) * vecLpNorm 2 A Y
  have hC : 0 ≤ Real.sqrt P * r := mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hYtop : vecLpNorm 2 A Y ≠ ∞ := hYnorm.eLpNorm_ne_top
  apply (ENNReal.toReal_le_toReal v.memL2.eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYtop)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  apply (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg
    (mul_nonneg hC ENNReal.toReal_nonneg) (by norm_num : (2 : ℕ) ≠ 0)).mp
  rw [hu₂, mul_pow, mul_pow, Real.sq_sqrt hP, hY₂']
  exact hi

end IsotropicDrift.Construction

end
