/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RegularRayKernel
public import IsotropicDrift.Foundations.DeRham.KernelLp
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Absolute majorization of the source-point ray integrand

For the ray, the majorant controls the time integral of the absolute integrand,
uniformly over truncations, before pairing or passing to the limit.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Scalar value integrand in the source-point ray parameter. -/
@[expose] noncomputable def rayValueIntegrand {d : ℕ} (θ f : Vec d → ℝ)
    (i : Fin d) (x z : Vec d) (v : ℝ) : ℝ :=
  v * (1 + v) ^ (d - 2) * θ (x + v • (x - z)) * (x i - z i) * f z

/-- A full positive-time ray section is absolutely integrable. The
diagonal vanishes due to its displacement factor. -/
theorem integrableOn_rayValueIntegrand {d : ℕ} {θ f : Vec d → ℝ}
    (hθ : Continuous θ) {c : Vec d} {R : ℝ} (hR : 0 < R)
    (hθB : Function.support θ ⊆ euclideanBall c R) {x z : Vec d} (i : Fin d) :
    IntegrableOn (rayValueIntegrand θ f i x z) (Ioi 0) := by
  have hcont : Continuous (rayValueIntegrand θ f i x z) := by
    unfold rayValueIntegrand
    fun_prop
  by_cases hne : x = z
  · subst z
    have he : rayValueIntegrand θ f i x x = (0 : ℝ → ℝ) := by
      funext v
      simp only [rayValueIntegrand, sub_self, mul_zero, zero_mul, Pi.zero_apply]
    rw [he]
    exact integrableOn_zero
  let L := (vecEuclideanNorm (x - c) + R) / vecEuclideanNorm (x - z)
  have hρ : 0 < vecEuclideanNorm (x - z) := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hzero (v : ℝ) (hv : L < v) : rayValueIntegrand θ f i x z v = 0 := by
    have hL : 0 < L := div_pos (add_pos_of_nonneg_of_pos (vecEuclideanNorm_nonneg _) hR) hρ
    have hpos : 0 < v := hL.trans hv
    have hnorm : vecEuclideanNorm (x - c) + R < vecEuclideanNorm (v • (x - z)) := by
      rw [vecEuclideanNorm_smul, abs_of_pos hpos]
      exact (div_lt_iff₀ hρ).mp hv
    have hθ0 : θ (x + v • (x - z)) = 0 := by
      apply Function.notMem_support.mp
      intro hy
      have hb := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp (hθB hy)
      have hdiff : (x + v • (x - z) - c) - (x - c) = v • (x - z) := by abel
      have ht := vecEuclideanNorm_add_le (x + v • (x - z) - c) (-(x - c))
      rw [← sub_eq_add_neg, hdiff, vecEuclideanNorm_neg] at ht
      linarith
    simp only [rayValueIntegrand, hθ0, mul_zero, zero_mul]
  have he : (Ioi (0 : ℝ)).indicator (rayValueIntegrand θ f i x z) =
      (Ioc 0 L).indicator (rayValueIntegrand θ f i x z) := by
    funext v
    by_cases hv : v ∈ Ioc 0 L
    · rw [indicator_of_mem hv, indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv.1)]
    · rw [indicator_of_notMem hv]
      by_cases hv' : v ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hv', hzero v (lt_of_not_ge fun hvL => hv ⟨hv', hvL⟩)]
      · exact indicator_of_notMem hv' _
  rw [← integrable_indicator_iff measurableSet_Ioi, he, integrable_indicator_iff measurableSet_Ioc]
  exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- On a ball containing both supports, the absolute time integral is
dominated by the truncated integrable order-one kernel. -/
theorem integral_abs_rayValueIntegrand_le {d : ℕ} (hd : 2 ≤ d)
    {θ f : Vec d → ℝ} {c : Vec d} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hθB : Function.support θ ⊆ euclideanBall c R) (hθM : ∀ x, |θ x| ≤ M)
    (hfB : Function.support f ⊆ euclideanBall c R) (x z : Vec d) (i : Fin d) :
    (∫ v in Ioi (0 : ℝ), |rayValueIntegrand θ f i x z v|) ≤
      (M * (2 * R) ^ 2 * (4 * R) ^ (d - 2)) * truncatedRayMajorant (3 * R) (x - z) * |f z| := by
  have hnonneg : 0 ≤ (M * (2 * R) ^ 2 * (4 * R) ^ (d - 2)) *
      truncatedRayMajorant (3 * R) (x - z) * |f z| :=
    mul_nonneg (mul_nonneg (by positivity) (truncatedRayMajorant_nonneg _ _)) (abs_nonneg _)
  by_cases hfz : f z = 0
  · simpa only [rayValueIntegrand, hfz, mul_zero, abs_zero, integral_zero] using hnonneg
  have hz := hfB hfz
  by_cases hx : x ∈ euclideanBall c R
  · by_cases hne : x = z
    · subst z
      simpa only [rayValueIntegrand, sub_self, mul_zero, zero_mul, abs_zero, integral_zero] using hnonneg
    let ρ := vecEuclideanNorm (x - z)
    have hρ : 0 < ρ := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h := integral_abs_rayProfile_le (e := 1) (g := fun _ y => θ y)
      (a := fun v => v * (1 + v) ^ (d - 2)) measurableSet_Ioi subset_rfl
      hR zero_le_one hM hx hz hne hθB hθM
      (fun v hv => by rw [pow_one, one_mul, abs_of_nonneg (by positivity)])
    have he : 1 + 1 + (d - 2) = d := by omega
    have hnorm : ρ ≤ 2 * R := vecEuclideanNorm_sub_le_ball_diameter hR hx hz
    have hball : x - z ∈ euclideanBall 0 (3 * R) := by
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), sub_zero]
      linarith
    have hexp : (1 : ℝ) - d = -((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      ring
    have hd' : d = (d - 1) + 1 := by omega
    have hmul : ρ * (M * (2 * R) ^ 2 * (4 * R) ^ (d - 2) / ρ ^ d) =
        M * (2 * R) ^ 2 * (4 * R) ^ (d - 2) / ρ ^ (d - 1) := by
      rw [show ρ ^ d = ρ ^ (d - 1) * ρ by conv_lhs => rw [hd', pow_succ]]
      field_simp [hρ.ne']
    rw [truncatedRayMajorant, indicator_of_mem hball, hexp,
      Real.rpow_neg (vecEuclideanNorm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
    simp only [rayValueIntegrand, abs_mul, integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [mul_comm _ |x i - z i|]
    refine (mul_le_mul (abs_apply_le_vecEuclideanNorm (x - z) i) ?_
      (integral_nonneg (fun _ => by positivity)) hρ.le).trans_eq hmul
    simpa only [one_mul, he, abs_mul] using h
  · rw [setIntegral_eq_zero_of_forall_eq_zero]
    · exact hnonneg
    · intro v hv
      have hy : x + v • (x - z) ∉ Function.support θ := fun hy =>
        hx ((convex_euclideanBall c R).segment_subset (hθB hy) hz
          (mem_segment_ray x z hv.le))
      simp only [rayValueIntegrand, Function.notMem_support.mp hy, zero_mul, mul_zero, abs_zero]

end IsotropicDrift.Foundations.DeRham
