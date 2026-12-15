/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.KernelLp
import IsotropicDrift.Foundations.Potentials.Kernel
import PDEFoundation.Analysis.RieszWeakType

/-!
# Physical-scale estimate of the kernel representative

Section 4 of an earlier version (S.6) and the later exterior estimates use the square-root
radius when the current is in (L^{2d}) and the averaging density is
bounded by its fixed unit-scale bound divided by the volume scale.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The order-one value bound at exponent (2d) is a dimensional constant
times the square root of the enclosing radius, for normalized densities. -/
theorem exists_enorm_skewHomotopy_apply_le_sqrt_radius {d : ℕ} (hd : 2 ≤ d) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {θ : Vec d → ℝ} {J : Vec d → Vec d} {c x : Vec d} {R : ℝ}
      (_hR : 0 < R), x ∈ euclideanBall c R → Measurable θ →
      Function.support θ ⊆ euclideanBall c R → (∀ y, |θ y| ≤ M₀ / R ^ d) →
      Function.support J ⊆ euclideanBall c R → AEMeasurable J volume →
      MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal (2 * (d : ℝ))) volume →
      ∀ i j, ‖skewHomotopy θ J x i j‖ₑ ≤
        ENNReal.ofReal (C * R ^ (1 / 2 : ℝ)) *
          eLpNorm (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal (2 * (d : ℝ))) volume := by
  obtain ⟨D, hD, hDb⟩ := Potentials.exists_eLpNorm_ball_rieszKernelOne_le d hd
  let B : ℝ := 8 * 4 ^ (d - 2) * M₀
  let C := B * D * 3 ^ (1 / 2 : ℝ)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro θ J c x R hR hx hθ hθB hθM hJB hJm hJ i j
  have hp : (d : ℝ) < 2 * (d : ℝ) := by linarith
  let q : ℝ := 2 * (d : ℝ) / (2 * (d : ℝ) - 1)
  let P := ENNReal.ofReal (2 * (d : ℝ))
  have hq : Real.conjExponent (2 * (d : ℝ)) = q := rfl
  have hk := (hDb (0 : Vec d) (3 * R) (by positivity))
  have hK : eLpNorm (truncatedRayMajorant (d := d) (3 * R)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (D * (3 * R) ^ (1 / 2 : ℝ)) := by
    change eLpNorm ((euclideanBall (0 : Vec d) (3 * R)).indicator
      (fun w => vecEuclideanNorm w ^ (1 - (d : ℝ)))) (ENNReal.ofReal q) volume ≤ _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_euclideanBall _ _)]
    simpa only [rieszKernelOne, zero_sub, vecEuclideanNorm_neg] using hk
  have hconst : 2 * (M₀ / R ^ d * (2 * R) ^ 2 * (4 * R) ^ (d - 2)) = B := by
    have hn : 2 + (d - 2) = d := by omega
    rw [mul_pow, mul_pow]
    have h := pow_ne_zero d hR.ne'
    dsimp only [B]
    calc
      _ = (8 * 4 ^ (d - 2) * M₀) * (R ^ 2 * R ^ (d - 2) / R ^ d) := by ring
      _ = 8 * 4 ^ (d - 2) * M₀ := by rw [← pow_add, hn, div_self h, mul_one]
  have h := (integrable_skewHomotopy_integrand_and_enorm_le hd hp hR
    (div_nonneg hM₀ (by positivity)) hx hθ hθB hθM hJB hJ hJm i j).2
  rw [hconst, hq] at h
  let N := eLpNorm (fun z => vecEuclideanNorm (J z)) P volume
  calc
    _ ≤ ENNReal.ofReal B * (N * ENNReal.ofReal (D * (3 * R) ^ (1 / 2 : ℝ))) :=
      h.trans (mul_le_mul_right (mul_le_mul_right hK N) _)
    _ = _ := by
      have hs : B * (D * (3 * R) ^ (1 / 2 : ℝ)) = C * R ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hR.le]
        dsimp only [C]
        ring
      rw [mul_left_comm (ENNReal.ofReal B), ← ENNReal.ofReal_mul hB, hs, mul_comm N]

end IsotropicDrift.Foundations.DeRham
