/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Unnormalized L² norms in the Poisson pairing

These conversions keep the norms as square roots of integrals until the
final normalization on the inner cube (Section 11).
-/

public section

open MeasureTheory Filter Set PDE

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {S T : Set (Vec d)}

/-- Square-root integral form of the scalar (L^2) seminorm. -/
theorem toReal_eLpNorm_two_eq_sqrt_sq {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict T)) :
    (eLpNorm f 2 (volume.restrict T)).toReal = Real.sqrt (∫ x in T, f x ^ 2) := by
  rw [← toReal_eLpNorm_two_sq_eq_integral_sq hf, Real.sqrt_sq ENNReal.toReal_nonneg]

/-- The triangle inequality for the square-root integral form of \(L^2\). -/
theorem sqrt_setIntegral_sq_add_le {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict T))
    (hg : MemLp g 2 (volume.restrict T)) :
    Real.sqrt (∫ x in T, (f x + g x) ^ 2) ≤
      Real.sqrt (∫ x in T, f x ^ 2) + Real.sqrt (∫ x in T, g x ^ 2) := by
  change Real.sqrt (∫ x in T, (f + g) x ^ 2) ≤ _
  rw [← toReal_eLpNorm_two_eq_sqrt_sq (hf.add hg), ← toReal_eLpNorm_two_eq_sqrt_sq hf,
    ← toReal_eLpNorm_two_eq_sqrt_sq hg, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

/-- Monotonicity of the unnormalized vector norm under restriction. -/
theorem sqrt_setIntegral_vecNormSq_mono {f : Vec d → Vec d} (hf : MemVectorL2On T f)
    (hs : S ⊆ T) :
    Real.sqrt (∫ x in S, vecNormSq (f x)) ≤ Real.sqrt (∫ x in T, vecNormSq (f x)) :=
  Real.sqrt_le_sqrt (setIntegral_mono_set (integrableOn_vecNormSq_of_memVectorL2On hf)
    (Eventually.of_forall fun _ => vecNormSq_nonneg _) (Eventually.of_forall hs))

/-- A pointwise bound by a vector gradient and a multiple of a scalar
value yields the corresponding (L^2) bound (Section 11). -/
theorem sqrt_setIntegral_vecNormSq_le_grad_add_value
    {v f : Vec d → Vec d} {g : Vec d → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hv : MemVectorL2On T v) (hf : MemVectorL2On T f) (hg : MemLp g 2 (volume.restrict T))
    (h : ∀ᵐ x ∂volume.restrict T,
      vecEuclideanNorm (v x) ≤ vecEuclideanNorm (f x) + a * |g x|) :
    Real.sqrt (∫ x in T, vecNormSq (v x)) ≤
      Real.sqrt (∫ x in T, vecNormSq (f x)) + a * Real.sqrt (∫ x in T, g x ^ 2) := by
  let F := fun x => vecEuclideanNorm (f x)
  let G := fun x => a * |g x|
  have hF : MemLp F 2 (volume.restrict T) := hf.memLp_vecEuclideanNorm
  have hG : MemLp G 2 (volume.restrict T) := hg.norm.const_mul a
  have hsq : ∀ᵐ x ∂volume.restrict T, vecNormSq (v x) ≤ (F x + G x) ^ 2 := h.mono fun x hx => by
    rw [← vecEuclideanNorm_sq]
    exact (sq_le_sq₀ (vecEuclideanNorm_nonneg _) (add_nonneg (vecEuclideanNorm_nonneg _)
      (mul_nonneg ha (abs_nonneg _)))).mpr hx
  have hmono := Real.sqrt_le_sqrt (integral_mono_ae
    (integrableOn_vecNormSq_of_memVectorL2On hv) (hF.add hG).integrable_sq hsq)
  refine hmono.trans ((sqrt_setIntegral_sq_add_le hF hG).trans_eq ?_)
  dsimp only [F, G]
  simp only [vecEuclideanNorm_sq, mul_pow, sq_abs, integral_const_mul,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- The (L^2) bound for a vector residual from its two terms (Section 11). -/
theorem sqrt_setIntegral_vecNormSq_sub_smul_le
    {q f : Vec d → Vec d} (hq : MemVectorL2On T q) (hf : MemVectorL2On T f) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∫ x in T, vecNormSq (q x - a • f x)) ≤
      Real.sqrt (∫ x in T, vecNormSq (q x)) + a * Real.sqrt (∫ x in T, vecNormSq (f x)) := by
  have hR : MemVectorL2On T (fun x => q x - a • f x) := fun i =>
    (hq i).sub ((hf i).const_mul a)
  have h := sqrt_setIntegral_vecNormSq_le_grad_add_value ha hR hq hf.memLp_vecEuclideanNorm
    (Eventually.of_forall fun x => by
      calc
        _ ≤ vecEuclideanNorm (q x) + vecEuclideanNorm (a • f x) := by
          calc
            _ ≤ vecEuclideanNorm (q x) + vecEuclideanNorm (-(a • f x)) :=
              vecEuclideanNorm_add_le _ _
            _ = _ := by rw [vecEuclideanNorm_neg]
        _ = _ := by
          rw [vecEuclideanNorm_smul, abs_of_nonneg ha, abs_of_nonneg (vecEuclideanNorm_nonneg _)])
  simpa only [vecEuclideanNorm_sq] using h

/-- Passing from an a.e. scalar bound to an unnormalized (L^2) bound
multiplies by the square root of the volume. -/
theorem sqrt_setIntegral_sq_le_const_mul_sqrt_volume {f : Vec d → ℝ}
    (hT : Bornology.IsBounded T) (hf : MemLp f 2 (volume.restrict T)) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᵐ x ∂volume.restrict T, |f x| ≤ K) :
    Real.sqrt (∫ x in T, f x ^ 2) ≤ K * Real.sqrt (volume.real T) := by
  let : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.mpr hT.measure_lt_top.ne
  have hsq : ∀ᵐ x ∂volume.restrict T, f x ^ 2 ≤ K ^ 2 := h.mono fun x hx => by
    rw [← sq_abs (f x)]
    exact (sq_le_sq₀ (abs_nonneg _) hK).mpr hx
  have hI := integral_mono_ae hf.integrable_sq (integrable_const _) hsq
  rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real T)] at hI
  exact (Real.sqrt_le_sqrt hI).trans_eq (by rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK])

end IsotropicDrift.Foundations.ConstitutiveCore
