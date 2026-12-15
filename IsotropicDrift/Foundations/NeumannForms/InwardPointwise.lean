/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardKernelBound

/-!
# The kernel bound for `I_{B*}`

Section 8 (`p.sweep`, homotopies): for `x ∈ B*`,
`|I_{B*}F(x)_{ij}| ≤ C ∫_{B*} |x - z|^{1-d} |F(z)| dz` with `C = C(d, θ)` independent of the ball
(the integral is a Lebesgue integral in `[0, ∞]`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

variable {d : ℕ}

theorem enorm_inwardHomotopy_le (hd : 2 ≤ d) {θ : Vec d → ℝ} (hθ : Continuous θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ (F : Vec d → Vec d) (x : Vec d),
      x ∈ euclideanBall c R → ∀ (i j : Fin d),
      ‖inwardHomotopy c R (scaledRoundDensity c R θ) F x i j‖ₑ ≤ ENNReal.ofReal C *
        ∫⁻ z in euclideanBall c R,
          ENNReal.ofReal ((vecEuclideanNorm (x - z) ^ (d - 1))⁻¹ * vecEuclideanNorm (F z)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  obtain ⟨M, hM⟩ := hθ.bounded_above_of_compact_support hθc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨4 * 4 ^ (k + 1) * M, by positivity, fun c R hR F x hx i j => ?_⟩
  have hdens0 : ∀ y ∉ euclideanBall c R, scaledRoundDensity c R θ y = 0 := by
    intro y hy
    have : R⁻¹ • (y - c) ∉ euclideanBall (0 : Vec (k + 2)) 1 := by
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos, sub_zero, vecEuclideanNorm_smul,
        abs_of_pos (inv_pos.mpr hR), not_lt, le_inv_mul_iff₀ hR, mul_one]
      by_contra hlt
      exact hy ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr (not_le.mp hlt))
    have h0 : θ (R⁻¹ • (y - c)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => this (hθs h)
    simp [scaledRoundDensity, h0]
  have hdensM : ∀ y, |scaledRoundDensity c R θ y| ≤ M / R ^ (k + 2) := by
    intro y
    have := hM (R⁻¹ • (y - c))
    rw [Real.norm_eq_abs] at this
    simp only [scaledRoundDensity, abs_mul, abs_inv, abs_pow, abs_of_pos hR, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hdenscont : Continuous (scaledRoundDensity c R θ) := by
    unfold scaledRoundDensity
    fun_prop
  change ‖∫ z in euclideanBall c R, _‖ₑ ≤ _
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  have hae : ∀ᵐ z ∂(volume.restrict (euclideanBall c R)), z ≠ x := by
    exact ae_restrict_of_ae ((Set.countable_singleton x).ae_notMem volume)
  filter_upwards [hae, ae_restrict_mem (measurableSet_euclideanBall c R)] with z hzx hz
  have hKn := vecEuclideanNorm_inwardKernel_le hdenscont hR hdens0 hdensM hx hz hzx.symm
  set K := inwardKernel (scaledRoundDensity c R θ) x z with hK
  have hn : 0 < vecEuclideanNorm (x - z) ^ (k + 1) := by
    have : 0 < vecEuclideanNorm (x - z) :=
      vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hzx.symm)
    positivity
  have hKi := abs_apply_le_vecEuclideanNorm K i
  have hKj := abs_apply_le_vecEuclideanNorm K j
  have hFi := abs_apply_le_vecEuclideanNorm (F z) i
  have hFj := abs_apply_le_vecEuclideanNorm (F z) j
  have hKb : vecEuclideanNorm K ≤ 2 * 4 ^ (k + 1) * M / vecEuclideanNorm (x - z) ^ (k + 1) := hKn
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), Real.norm_eq_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hFn := vecEuclideanNorm_nonneg (F z)
  have hKn0 := vecEuclideanNorm_nonneg K
  calc |K i * F z j - K j * F z i| ≤ |K i| * |F z j| + |K j| * |F z i| := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ vecEuclideanNorm K * vecEuclideanNorm (F z) + vecEuclideanNorm K * vecEuclideanNorm (F z) := by
        gcongr
    _ ≤ 2 * (2 * 4 ^ (k + 1) * M / vecEuclideanNorm (x - z) ^ (k + 1)) * vecEuclideanNorm (F z) := by
        nlinarith
    _ = 4 * 4 ^ (k + 1) * M * ((vecEuclideanNorm (x - z) ^ (k + 1))⁻¹ * vecEuclideanNorm (F z)) := by
        field_simp
        ring

end IsotropicDrift.Foundations.NeumannForms
