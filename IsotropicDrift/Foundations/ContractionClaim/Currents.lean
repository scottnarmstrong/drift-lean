/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.Weights
public import PDEFoundation.Sobolev.H1.VectorMeanOscillation
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import Mathlib.MeasureTheory.Integral.Average

/-! # The current estimate for the mean of the weighted field

The duality and Cauchy–Schwarz argument of
Section 10.
-/

public section

open MeasureTheory Matrix PDE
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations.ContractionClaim

variable {d : ℕ} {U : Set (Vec d)} {c : Vec d → Mat d} {μ M : ℝ}

private theorem dot_vectorIntegralAverage (hU : volume U < ⊤)
    {G : Vec d → Vec d} (hG : MemVectorL2On U G) (a : Vec d) :
    a ⬝ᵥ vectorIntegralAverage U G = integralAverage U (fun x => a ⬝ᵥ G x) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.ne
  have h (i : Fin d) : Integrable (fun x => G x i) (volume.restrict U) :=
    (hG i).integrable (by norm_num)
  simp only [dotProduct, vectorIntegralAverage_apply, integralAverage,
    integral_finsetSum _ (fun i _ => (h i).const_mul (a i)), Finset.mul_sum,
    integral_const_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem abs_average_vecDot_le {F G : Vec d → Vec d}
    (hF : MemVectorL2On U F) (hG : MemVectorL2On U G) :
    |integralAverage U (fun x => vecDot (F x) (G x))| ≤
      Real.sqrt (integralAverage U (fun x => vecNormSq (F x))) *
        Real.sqrt (integralAverage U (fun x => vecNormSq (G x))) := by
  have hv : 0 ≤ (volume U).toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  simp only [integralAverage, abs_mul, abs_of_nonneg hv, Real.sqrt_mul hv]
  calc
    _ ≤ (volume U).toReal⁻¹ *
        (Real.sqrt (∫ x in U, vecNormSq (F x)) * Real.sqrt (∫ x in U, vecNormSq (G x))) :=
      mul_le_mul_of_nonneg_left (abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul hF hG) hv
    _ = _ := by
      rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt hv]

/-- Under the current hypothesis (c), the weighted and unweighted gradient means
differ by at most the square root of the weighted energy times `√ξ₁`. -/
theorem vecEuclideanNorm_weighted_mean_sub_le
    (h : EllipticOn U c μ M) (hU : volume U < ⊤) {ξ₁ : ℝ} (hξ₁ : 0 ≤ ξ₁)
    (v : H1Function U)
    (hcurrent : ∀ a : Vec d, ∃ J : Vec d → Vec d,
      IsSolenoidalZero U (fun x => J x - a) ∧
      (⨍ x in U, vecEuclideanNorm (ellipticNormalizer (c x) *ᵥ J x - a) ^ 2) ≤
        ξ₁ * vecEuclideanNorm a ^ 2) :
    let Y := fun x => CFC.sqrt (symmPart (c x)) *ᵥ v.grad x
    vecEuclideanNorm (vectorIntegralAverage U Y - vectorIntegralAverage U v.grad) ≤
      Real.sqrt ξ₁ * Real.sqrt (⨍ x in U, vecEuclideanNorm (Y x) ^ 2) := by
  intro Y
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.ne
  have hY : MemVectorL2On U Y := memVectorL2On_sqrt_symmPart_mulVec h v.gradMemL2
  let a := vectorIntegralAverage U Y - vectorIntegralAverage U v.grad
  obtain ⟨J, hJ, hJbound⟩ := hcurrent a
  have hJmem : MemVectorL2On U J := fun i => by
    have hi := (hJ.1 i).add (memLp_const (a i))
    change MemLp (fun x => (J x i - a i) + a i) 2 (volume.restrict U) at hi
    simpa only [sub_add_cancel] using hi
  let E := fun x => ellipticNormalizer (c x) *ᵥ J x - a
  have hE : MemVectorL2On U E :=
    memVectorL2On_sub_const (memVectorL2On_ellipticNormalizer_mulVec h hJmem) hU a
  have hpair : (∫ x in U, vecDot (E x) (Y x)) =
      (∫ x in U, a ⬝ᵥ v.grad x) - ∫ x in U, a ⬝ᵥ Y x := by
    have hcongr : (fun x => vecDot (E x) (Y x)) =ᵐ[volume.restrict U]
        fun x => vecDot (J x - a) (v.grad x) + a ⬝ᵥ v.grad x - a ⬝ᵥ Y x := by
      filter_upwards [ae_vecDot_ellipticNormalizer_sqrt (G := v.grad) (J := J) h] with x hx
      change (ellipticNormalizer (c x) *ᵥ J x - a) ⬝ᵥ Y x =
        (J x - a) ⬝ᵥ v.grad x + a ⬝ᵥ v.grad x - a ⬝ᵥ Y x
      change (ellipticNormalizer (c x) *ᵥ J x) ⬝ᵥ Y x = J x ⬝ᵥ v.grad x at hx
      rw [sub_dotProduct, hx]
      have heq : J x - a + a = J x := sub_add_cancel _ _
      rw [← add_dotProduct, heq]
    have ha : MemVectorL2On U (fun _ => a) := fun i => memLp_const (a i)
    have h₁ := integrableOn_vecDot_of_memVectorL2On hJ.1 v.gradMemL2
    have h₂ := integrableOn_vecDot_of_memVectorL2On ha v.gradMemL2
    have h₃ := integrableOn_vecDot_of_memVectorL2On ha hY
    rw [integral_congr_ae hcongr]
    have hf : IntegrableOn (fun x => vecDot (J x - a) (v.grad x) + vecDot a (v.grad x))
        U volume := h₁.add h₂
    change (∫ x in U, vecDot (J x - a) (v.grad x) + vecDot a (v.grad x) -
      vecDot a (Y x)) = (∫ x in U, vecDot a (v.grad x)) - ∫ x in U, vecDot a (Y x)
    rw [integral_sub hf h₃, integral_add h₁ h₂, hJ.2 v, zero_add]
  have hdot : a ⬝ᵥ a = -integralAverage U (fun x => vecDot (E x) (Y x)) := by
    change a ⬝ᵥ (vectorIntegralAverage U Y - vectorIntegralAverage U v.grad) = _
    rw [dotProduct_sub, dot_vectorIntegralAverage hU hY,
      dot_vectorIntegralAverage hU v.gradMemL2 a]
    simp only [integralAverage, hpair]
    ring
  have hsq : vecEuclideanNorm a ^ 2 = a ⬝ᵥ a := vecEuclideanNorm_sq a
  have hCS := abs_average_vecDot_le hE hY
  rw [← abs_neg, ← hdot, ← hsq, abs_of_nonneg (sq_nonneg _)] at hCS
  have hbound : integralAverage U (fun x => vecNormSq (E x)) ≤ ξ₁ * vecEuclideanNorm a ^ 2 := by
    simpa only [setAverage_eq, integralAverage, Measure.real, smul_eq_mul, vecEuclideanNorm_sq] using hJbound
  have hroot := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_mul hξ₁, Real.sqrt_sq (vecEuclideanNorm_nonneg _)] at hroot
  have hmul := mul_le_mul_of_nonneg_right hroot
    (Real.sqrt_nonneg (integralAverage U (fun x => vecNormSq (Y x))))
  have hle := hCS.trans hmul
  by_cases ha : vecEuclideanNorm a = 0
  · change vecEuclideanNorm a ≤ _
    rw [ha]
    positivity
  · have hpos := lt_of_le_of_ne (vecEuclideanNorm_nonneg _) (Ne.symm ha)
    rw [show (⨍ x in U, vecEuclideanNorm (Y x) ^ 2) =
        integralAverage U (fun x => vecNormSq (Y x)) by
      simp only [setAverage_eq, integralAverage, Measure.real, smul_eq_mul, vecEuclideanNorm_sq]]
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ = vecEuclideanNorm a ^ 2 := by rw [pow_two]
      _ ≤ _ := hle.trans_eq (by ring)

end IsotropicDrift.Foundations.ContractionClaim

end
