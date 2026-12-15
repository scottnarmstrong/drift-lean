/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import PDEFoundation.Measure.L2CoverGluing
import PDEFoundation.Sobolev.Ch4.LipschitzProduct
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Localized cutoff gradients in the Poisson pairing

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U A B : Set (Vec d)}

private theorem sqrt_vec_energy_le_of_support {F G : Vec d → Vec d}
    (hB : MeasurableSet B) (hF : MemVectorL2On A F) (hG : MemVectorL2On B G)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ᵐ x ∂volume.restrict A,
      vecEuclideanNorm (F x) ≤ c * vecEuclideanNorm (B.indicator G x)) :
    Real.sqrt (∫ x in A, vecNormSq (F x)) ≤ c * Real.sqrt (∫ x in B, vecNormSq (G x)) := by
  have hm : MemVectorL2On univ (B.indicator G) := by
    intro i
    change MemLp _ 2 (volume.restrict univ)
    rw [Measure.restrict_univ]
    have hi := (memLp_indicator_iff_restrict hB).mpr (hG i)
    convert hi using 1
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  have h := sqrt_setIntegral_vecNormSq_le_mul_of_ae_vecEuclideanNorm_le hF
    (fun i => (hm i).mono_measure (Measure.restrict_mono_set volume (subset_univ A))) hc hbound
  apply h.trans
  gcongr
  have he : (fun x => vecNormSq (B.indicator G x)) = B.indicator (fun x => vecNormSq (G x)) := by
    ext x
    by_cases hx : x ∈ B <;> simp [hx, vecNormSq, vecDot]
  rw [he, setIntegral_indicator hB]
  rw [inter_comm]
  exact setIntegral_mono_set (integrableOn_vecNormSq_of_memVectorL2On hG)
    (.of_forall fun _ => vecNormSq_nonneg _) inter_subset_left.eventuallyLE

private theorem gradient_terms_memL2 (hU : IsOpen U) (φ : H10Function U)
    {ξ : Vec d → ℝ} {L : ℝ} (hL : 0 ≤ L) (hξ : EucLip L ξ)
    (hξrange : ∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) :
    MemVectorL2On U (fun x => ξ x • φ.grad x) ∧
    MemVectorL2On U (fun x => φ.toFun x • classicalGradient ξ x) := by
  have hval (x : Vec d) : |ξ x| ≤ 1 :=
    (abs_of_nonneg (hξrange x).1).trans_le (hξrange x).2
  have hfirst (i : Fin d) : MemLp (fun x => ξ x * φ.grad x i) 2 (volume.restrict U) := by
    have hg : MemLp (fun x => φ.grad x i) 2 (volume.restrict U) := φ.gradMemL2 i
    refine hg.mono ((hξ.continuous hL).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hval x)
  refine ⟨hfirst, fun i => ?_⟩
  have hsum := (mulLip hU φ.toH1Function hξ hL hval).gradMemL2 i
  convert hsum.sub (hfirst i) using 1
  ext x
  change φ.toFun x * classicalGradient ξ x i =
    ξ x * φ.grad x i + φ.toFun x * classicalGradient ξ x i - ξ x * φ.grad x i
  ring

/-- On the remainder of the inner cube, the gradient of the cutoff test is
controlled by the gradient on the strip and exceptional cover and by the
test value on the narrower strip, as in Section 15. -/
theorem cutoff_gradient_energy_on_remainder (hU : IsOpen U) {O S B T : Set (Vec d)}
    (hOU : O ⊆ U) (hSU : S ⊆ U) (hBU : B ⊆ U) (hTU : T ⊆ U)
    (hS : MeasurableSet S) (hB : MeasurableSet B) (hT : MeasurableSet T)
    (hO : ∀ᵐ x ∂volume.restrict O, x ∈ S ∪ B)
    {ξ : Vec d → ℝ} {L : ℝ} (hL : 0 ≤ L) (hξ : EucLip L ξ)
    (hξrange : ∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1)
    (hgrad : ∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ L)
    (hgrad₀ : ∀ x ∈ U, x ∉ T → classicalGradient ξ x = 0)
    (φ : H10Function U) :
    Real.sqrt (∫ x in O, vecNormSq (ξ x • φ.grad x + φ.toFun x • classicalGradient ξ x)) ≤
      Real.sqrt (∫ x in S, vecNormSq (φ.grad x)) +
        Real.sqrt (∫ x in B, vecNormSq (φ.grad x)) +
        L * Real.sqrt (∫ x in T, φ.toFun x ^ 2) := by
  have restrictLp {V : Set (Vec d)} (hVU : V ⊆ U) {F : Vec d → Vec d}
      (hF : MemVectorL2On U F) : MemVectorL2On V F :=
    fun i => (hF i).mono_measure (Measure.restrict_mono_set volume hVU)
  let μ := volume.restrict O
  let G := φ.grad
  let D := fun x => φ.toFun x • classicalGradient ξ x
  obtain ⟨hξG, hD⟩ := gradient_terms_memL2 hU φ hL hξ hξrange
  have hξG' := restrictLp hOU hξG
  have hD' := restrictLp hOU hD
  have hpart : Real.sqrt (∫ x in O, vecNormSq (ξ x • G x)) ≤
      Real.sqrt (∫ x in S, vecNormSq (G x)) + Real.sqrt (∫ x in B, vecNormSq (G x)) := by
    have hsub := sqrt_vec_energy_le_of_support (hS.union hB) hξG'
      (restrictLp (union_subset hSU hBU) φ.gradMemL2) zero_le_one (by
        filter_upwards [hO] with x hx
        rw [indicator_of_mem hx, vecEuclideanNorm_smul, one_mul]
        exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (by
          rw [abs_of_nonneg (hξrange x).1]
          exact (hξrange x).2))
    rw [one_mul] at hsub
    refine hsub.trans ?_
    have hGi := integrableOn_vecNormSq_of_memVectorL2On φ.gradMemL2
    have hsplit := setIntegral_union_le_of_nonneg (hGi.mono_set hSU) (hGi.mono_set hBU)
      (fun x => vecNormSq_nonneg (G x))
    have hS₀ : 0 ≤ ∫ x in S, vecNormSq (G x) := integral_nonneg fun _ => vecNormSq_nonneg _
    have hB₀ : 0 ≤ ∫ x in B, vecNormSq (G x) := integral_nonneg fun _ => vecNormSq_nonneg _
    refine (Real.sqrt_le_sqrt hsplit).trans ((Real.sqrt_le_left (by positivity)).mpr ?_)
    nlinarith only [Real.sq_sqrt hS₀, Real.sq_sqrt hB₀,
      mul_nonneg (Real.sqrt_nonneg (∫ x in S, vecNormSq (G x)))
        (Real.sqrt_nonneg (∫ x in B, vecNormSq (G x)))]
  have hrest : Real.sqrt (∫ x in O, vecNormSq (D x)) ≤
      L * Real.sqrt (∫ x in T, φ.toFun x ^ 2) := by
    have hφT := φ.toH1Function.memL2.mono_measure (Measure.restrict_mono_set volume hTU)
    have hDInt := integrableOn_vecNormSq_of_memVectorL2On hD'
    let f := fun x => φ.toFun x ^ 2
    have hInt : IntegrableOn (T.indicator f) O := by
      exact ((integrable_indicator_iff hT).mpr hφT.integrable_sq).integrableOn
    have hbound : ∀ᵐ x ∂μ, vecNormSq (D x) ≤ L ^ 2 * T.indicator f x := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hOU)
        (ae_restrict_mem hU.measurableSet)] with x hx
      by_cases h : x ∈ T
      · rw [indicator_of_mem h, show D x = φ.toFun x • classicalGradient ξ x from rfl,
          vecNormSq_smul, ← vecEuclideanNorm_sq]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hgrad x) 2)
          (sq_nonneg (φ.toFun x))).trans_eq (mul_comm _ _)
      · change vecNormSq (φ.toFun x • classicalGradient ξ x) ≤ _
        rw [hgrad₀ x hx h, smul_zero, indicator_of_notMem h, mul_zero]
        simp [vecNormSq, vecDot]
    have hm := integral_mono_ae hDInt (hInt.const_mul (L ^ 2)) hbound
    rw [integral_const_mul, setIntegral_indicator hT] at hm
    have ht : (∫ x in O ∩ T, f x) ≤ ∫ x in T, f x :=
      setIntegral_mono_set hφT.integrable_sq (.of_forall fun _ => sq_nonneg _) inter_subset_right.eventuallyLE
    have hn := Real.sqrt_le_sqrt (hm.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg L)))
    rwa [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL] at hn
  exact (sqrt_setIntegral_vecNormSq_add_le hξG' hD').trans (add_le_add hpart hrest)

end IsotropicDrift.Foundations.DirichletCore
