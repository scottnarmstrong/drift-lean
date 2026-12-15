/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayKernel

/-!
# Size of the undifferentiated skew homotopy kernel

The estimate after (e.homotopy) in Section 4 of an earlier version, used in the exterior skew
estimates of Sections 4 and 11.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Two points of a round ball are at distance at most its diameter. -/
theorem vecEuclideanNorm_sub_le_ball_diameter {d : ℕ} {x y c : Vec d}
    {R : ℝ} (hR : 0 < R) (hx : x ∈ euclideanBall c R) (hy : y ∈ euclideanBall c R) :
    vecEuclideanNorm (x - y) ≤ 2 * R := by
  have hsplit : x - y = (x - c) + (c - y) := by abel
  rw [hsplit]
  apply (vecEuclideanNorm_add_le _ _).trans
  rw [vecEuclideanNorm_sub_comm c y]
  have hxR := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
  have hyR := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
  linarith

/-- Values beyond the last ray intersection with the enclosing ball vanish. -/
theorem ray_density_zero_of_lt {d : ℕ} {θ : Vec d → ℝ} {x z c : Vec d}
    {R v : ℝ} (hR : 0 < R) (hx : x ∈ euclideanBall c R)
    (hθ : Function.support θ ⊆ euclideanBall c R) (hne : x ≠ z)
    (hv : 2 * R / vecEuclideanNorm (x - z) < v) :
    θ (x + v • (x - z)) = 0 := by
  have hρ : 0 < vecEuclideanNorm (x - z) :=
    vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hvpos : 0 < v := (div_pos (by positivity) hρ).trans hv
  by_contra hy
  have hdist := vecEuclideanNorm_sub_le_ball_diameter hR
    (hθ (show x + v • (x - z) ∈ Function.support θ from hy)) hx
  rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_pos hvpos] at hdist
  exact (not_le_of_gt ((div_lt_iff₀ hρ).mp hv)) hdist

/-- The transformed kernel has the manuscript's order-minus-one pointwise
size on any round ball. The density has bound `M` and is supported in the ball.
For a scaled density with `M = M₀ / R^d`, the numerator is independent of `R`. -/
theorem vecEuclideanNorm_rayKernel_le {d : ℕ} {θ : Vec d → ℝ} {x z c : Vec d}
    {R M : ℝ} (hd : 2 ≤ d) (hR : 0 < R) (hM : 0 ≤ M)
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) (hne : x ≠ z)
    (hθ : Function.support θ ⊆ euclideanBall c R) (hθM : ∀ y, |θ y| ≤ M) :
    vecEuclideanNorm (rayKernel θ x z) ≤
      M * (2 * R)^2 * (4 * R)^(d - 2) / vecEuclideanNorm (x - z)^(d - 1) := by
  let ρ := vecEuclideanNorm (x - z)
  have hρ : 0 < ρ := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let L := 2 * R / ρ
  have hL : 0 < L := div_pos (by positivity) hρ
  let f : ℝ → ℝ := fun v => v * (1 + v) ^ (d - 2) * θ (x + v • (x - z))
  have hrestrict : rayWeight θ x z = ∫ v in Ioc 0 L, f v := by
    change (∫ v in Ioi 0, f v) = _
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun v => by
      by_cases hv : v ∈ Ioc 0 L
      · rw [indicator_of_mem hv, indicator_of_mem (show v ∈ Ioi 0 from hv.1)]
      · rw [indicator_of_notMem hv]
        by_cases hv0 : v ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hv0]
          have hvL : L < v := lt_of_not_ge (fun h => hv ⟨hv0, h⟩)
          change v * (1 + v) ^ (d - 2) * θ (x + v • (x - z)) = 0
          rw [ray_density_zero_of_lt hR hx hθ hne hvL, mul_zero]
        · exact indicator_of_notMem hv0 _
  have hpoint : ∀ v ∈ Ioc 0 L, |f v| ≤ L * (1 + L) ^ (d - 2) * M := by
    intro v ⟨hv, hvL⟩
    change 0 < v at hv
    change v ≤ L at hvL
    rw [show f v = v * (1 + v) ^ (d - 2) * θ (x + v • (x - z)) from rfl,
      abs_mul, abs_of_nonneg (mul_nonneg hv.le (by positivity))]
    exact mul_le_mul
      (mul_le_mul hvL (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (by positivity) hL.le)
      (hθM _) (abs_nonneg _) (by positivity)
  have hsize : |rayWeight θ x z| ≤ L * (L * (1 + L) ^ (d - 2) * M) := by
    rw [hrestrict]
    refine abs_integral_le_integral_abs.trans ?_
    calc
      (∫ v in Ioc 0 L, |f v|) ≤ ∫ _ in Ioc 0 L, L * (1 + L) ^ (d - 2) * M := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _))
        · exact integrable_const _
        · exact (ae_restrict_mem measurableSet_Ioc).mono hpoint
      _ = _ := by
        rw [setIntegral_const]
        simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hL.le]
  have hρR := vecEuclideanNorm_sub_le_ball_diameter hR hx hz
  have hone : 1 + L ≤ 4 * R / ρ := by
    apply (le_div_iff₀ hρ).mpr
    dsimp [L]
    rw [add_mul, div_mul_cancel₀ _ hρ.ne', one_mul]
    change ρ ≤ 2 * R at hρR
    linarith
  rw [rayKernel, vecEuclideanNorm_smul]
  change |rayWeight θ x z| * ρ ≤ _
  calc
    _ ≤ (L * (L * (1 + L) ^ (d - 2) * M)) * ρ :=
      mul_le_mul_of_nonneg_right hsize hρ.le
    _ ≤ (L * (L * (4 * R / ρ) ^ (d - 2) * M)) * ρ := by
      gcongr
    _ = _ := by
      have hexp : d - 1 = (d - 2) + 1 := by omega
      dsimp only [L]
      change (2 * R / ρ * (2 * R / ρ * (4 * R / ρ) ^ (d - 2) * M)) * ρ =
        M * (2 * R)^2 * (4 * R)^(d - 2) / ρ^(d - 1)
      rw [hexp, pow_succ, div_pow]
      field_simp [hρ.ne']
      ring

end IsotropicDrift.Foundations.DeRham
