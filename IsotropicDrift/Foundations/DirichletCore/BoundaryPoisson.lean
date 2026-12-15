/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Strips.PoissonCollar
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.DirichletCore.ResidualPoisson
import IsotropicDrift.Foundations.Strips.PoissonStrip
import PDEFoundation.Euler.L2Limit
import PDEFoundation.Sobolev.Ch4.LipschitzProduct
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The boundary terms in the Poisson pairing

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra

namespace IsotropicDrift.Foundations.DirichletCore

private theorem gradient_one_sub {d : ℕ} (f : Vec d → ℝ) (x : Vec d) :
    classicalGradient (fun y => 1 - f y) x = -classicalGradient f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · have h := (hasFDerivAt_const (c := (1 : ℝ)) x).sub hf.hasFDerivAt
    have he : fderiv ℝ (fun y => 1 - f y) x = 0 - fderiv ℝ f x := h.fderiv
    funext j
    rw [classicalGradient_apply, he, Pi.neg_apply, classicalGradient_apply]
    simp
  · have hg : ¬ DifferentiableAt ℝ (fun y => 1 - f y) x := by
      intro hg
      have h := (differentiableAt_const (c := (1 : ℝ))).sub hg
      have he : ((fun _ : Vec d => (1 : ℝ)) - fun y => 1 - f y) = f := by
        funext y
        change 1 - (1 - f y) = f y
        ring
      exact hf (he ▸ h)
    funext j
    rw [classicalGradient_apply, fderiv_zero_of_not_differentiableAt hg,
      Pi.neg_apply, classicalGradient_apply, fderiv_zero_of_not_differentiableAt hf]
    simp

private theorem real_L2_eq_sqrt {d : ℕ} {U : Set (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    (eLpNorm f 2 (volume.restrict U)).toReal = Real.sqrt (∫ x in U, f x ^ 2) := by
  rw [← toReal_eLpNorm_two_sq_eq_integral_sq hf, Real.sqrt_sq ENNReal.toReal_nonneg]

/-- The last two terms of the comparison identity each obey the strip
estimate in Section 15. The coefficient σ is absorbed using σ ≤ 2. -/
theorem exists_abs_poisson_boundary_terms_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R l σ : ℝ}, 0 < l → 3 * l ≤ R →
      1 / 2 ≤ σ → σ ≤ 2 →
      let U := cube z R
      let S := Strips.cubeBoundaryStrip z R (2 * l)
      ∀ {ξ : Vec d → ℝ}, EucLip l⁻¹ ξ →
      (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) →
      (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ l⁻¹) →
      (∀ x ∈ U, x ∉ S → ξ x = 1 ∧ classicalGradient ξ x = 0) →
      ∀ {h : Vec d → ℝ}, MemLp h 2 (volume.restrict U) →
      ∀ φ : H10Function U,
      (∀ ψ : H10Function U,
        σ * (∫ x in U, vecDot (φ.grad x) (ψ.grad x)) = ∫ x in U, h x * ψ.toFun x) →
      ∀ (V : H1Function U) {F : Vec d → ℝ}, MemLp F 2 (volume.restrict U) →
      |σ * ∫ x in U, vecDot (V.grad x)
          ((1 - ξ x) • φ.grad x - φ.toFun x • classicalGradient ξ x)| +
        |∫ x in U, (1 - ξ x) * F x * φ.toFun x| ≤
          C * Real.sqrt (l * R) *
            (Real.sqrt (∫ x in U, vecNormSq (V.grad x)) + l * Real.sqrt (∫ x in U, F x ^ 2)) *
            Real.sqrt (∫ x in U, h x ^ 2) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Cr, hCr, hr⟩ := exists_abs_poisson_remainder_pairing_le d hd
  obtain ⟨Cs, hCs, hs⟩ := Strips.exists_cube_poisson_strip_bound d
  let C := max (2 * Cr) (2 * Cs * Real.sqrt 2)
  refine ⟨C, (mul_nonneg two_pos.le hCr).trans (le_max_left _ _), ?_⟩
  intro z R l σ hl hlR hσ hσ₂ U S ξ hξ hξr hgrad hzero h hh φ hφ V F hF
  have hσ₀ : 0 ≤ σ := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hσ
  let η := fun x => 1 - ξ x
  have hη : EucLip l⁻¹ η := by
    simpa only [zero_add] using (EucLip.const (d := d) 1).sub hξ
  have hηr (x : Vec d) : 0 ≤ η x ∧ η x ≤ 1 :=
    ⟨sub_nonneg.mpr (hξr x).2, sub_le_self _ (hξr x).1⟩
  have hU : IsOpen U := PoincareForms.isOpen_cube z R
  have hS : MeasurableSet S := (hU.inter
    (isOpen_lt (Metric.continuous_infDist_pt (frontier U)) continuous_const)).measurableSet
  have hSU : S ⊆ U := fun _ hx => hx.1
  have hS₃ : S ⊆ Strips.cubeBoundaryStrip z R (3 * l) :=
    fun x hx => ⟨hx.1, hx.2.trans (by linarith only [hl])⟩
  have hgradη (x : Vec d) : vecEuclideanNorm (classicalGradient η x) ≤ l⁻¹ := by
    rw [show classicalGradient η x = -classicalGradient ξ x from gradient_one_sub ξ x,
      ← neg_one_smul ℝ (classicalGradient ξ x), vecEuclideanNorm_smul, abs_neg, abs_one, one_mul]
    exact hgrad x
  have hgradη₀ (x : Vec d) (hx : x ∈ U) (hn : x ∉ S) : classicalGradient η x = 0 := by
    rw [show classicalGradient η x = -classicalGradient ξ x from gradient_one_sub ξ x,
      (hzero x hx hn).2, neg_zero]
  let D := fun x => (1 - ξ x) • φ.grad x - φ.toFun x • classicalGradient ξ x
  have hD (x : Vec d) : η x • φ.grad x + φ.toFun x • classicalGradient η x = D x := by
    rw [show classicalGradient η x = -classicalGradient ξ x from gradient_one_sub ξ x,
      smul_neg, ← sub_eq_add_neg]
  have hD₀ (x : Vec d) (hx : x ∈ U) (hn : x ∉ S) : D x = 0 := by
    rw [← hD, hgradη₀ x hx hn, show η x = 0 by simp [η, (hzero x hx hn).1],
      zero_smul, smul_zero, add_zero]
  let A := Real.sqrt (∫ x in U, vecNormSq (V.grad x))
  let B := Real.sqrt (∫ x in U, F x ^ 2)
  let N := Real.sqrt (∫ x in U, h x ^ 2)
  have heq : (∫ x in U, vecDot (V.grad x) (D x)) = ∫ x in S, vecDot (V.grad x) (D x) := by
    rw [← inter_eq_right.mpr hSU, ← setIntegral_indicator hS]
    apply setIntegral_congr_fun hU.measurableSet
    intro x hx
    by_cases hn : x ∈ S
    · rw [indicator_of_mem hn]
    · rw [indicator_of_notMem hn]
      change vecDot (V.grad x) (D x) = 0
      rw [hD₀ x hx hn]
      simp [vecDot]
  have hJ : MemVectorL2On S V.grad :=
    fun i => (V.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hSU)
  have hrem := hr z hl hlR hσ hSU (empty_subset U) MeasurableSet.empty
    (by filter_upwards [ae_restrict_mem hS] with x hx; exact Or.inl (hS₃ hx))
    hη hηr hgradη hgradη₀ hh φ hφ hJ
  simp only [hD, measure_empty, ENNReal.toReal_zero] at hrem
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [Real.zero_rpow (one_div_ne_zero (ne_of_gt hdpos)), add_zero] at hrem
  have hA : Real.sqrt (∫ x in S, vecNormSq (V.grad x)) ≤ A :=
    Real.sqrt_le_sqrt (setIntegral_mono_set (integrableOn_vecNormSq_of_memVectorL2On V.gradMemL2)
      (.of_forall fun _ => vecNormSq_nonneg _) hSU.eventuallyLE)
  have hfirst : |σ * ∫ x in U, vecDot (V.grad x) (D x)| ≤ C * Real.sqrt (l * R) * A * N := by
    rw [heq, abs_mul, abs_of_nonneg hσ₀]
    calc
      _ ≤ σ * (Cr * Real.sqrt (l * R) * A * N) := by
        exact mul_le_mul_of_nonneg_left (hrem.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA (mul_nonneg hCr (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _))) hσ₀
      _ ≤ (2 * Cr) * Real.sqrt (l * R) * A * N := by
        rw [show (2 * Cr) * Real.sqrt (l * R) * A * N = 2 * (Cr * Real.sqrt (l * R) * A * N) by ring]
        exact mul_le_mul_of_nonneg_right hσ₂ (by dsimp only [A, N]; positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  let φη := fun x => η x * φ.toFun x
  have hφη : MemL2On U φη := mulLip_memL2 φ.toH1Function hη (inv_nonneg.mpr hl.le)
    (fun x => (abs_of_nonneg (hηr x).1).trans_le (hηr x).2)
  have heη (x : Vec d) (hx : x ∈ U) (hn : x ∉ S) : φη x = 0 := by
    simp [φη, η, (hzero x hx hn).1]
  have hφηnorm : Real.sqrt (∫ x in U, φη x ^ 2) ≤ Real.sqrt (∫ x in S, φ.toFun x ^ 2) := by
    apply Real.sqrt_le_sqrt
    have hI : IntegrableOn (fun x => φ.toFun x ^ 2) S := (show
        IntegrableOn (fun x => φ.toFun x ^ 2) U volume from φ.toH1Function.memL2.integrable_sq).mono_set hSU
    rw [← inter_eq_right.mpr hSU, ← setIntegral_indicator hS]
    apply integral_mono_ae hφη.integrable_sq
      ((integrable_indicator_iff hS).mpr hI).integrableOn
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    by_cases hn : x ∈ S
    · rw [indicator_of_mem hn, show φη x = η x * φ.toFun x from rfl, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by
        simpa using pow_le_pow_left₀ (hηr x).1 (hηr x).2 2)
    · rw [indicator_of_notMem hn, heη x hx hn, zero_pow two_ne_zero]
  have hstrip := hs z (mul_pos (by norm_num : (0 : ℝ) < 2) hl)
    (show 2 * l ≤ R by linarith only [hl, hlR]) hσ hh φ hφ
  have hval : Real.sqrt (∫ x in S, φ.toFun x ^ 2) ≤
      (2 * Cs * Real.sqrt 2) * Real.sqrt (l * R) * l * N := by
    have hv := (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hstrip
    have hm := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * l by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * l ≠ 0), one_mul,
      show 2 * l * R = 2 * (l * R) by ring, Real.sqrt_mul (by norm_num)] at hm
    exact hm.trans_eq (by dsimp only [N]; ring)
  have hsecond : |∫ x in U, (1 - ξ x) * F x * φ.toFun x| ≤ C * Real.sqrt (l * R) * (l * B) * N := by
    have he : (fun x => (1 - ξ x) * F x * φ.toFun x) = fun x => F x * φη x := by
      funext x
      dsimp only [φη, η]
      ring
    rw [he]
    have hpair := abs_integral_mul_le_eLpNorm_two hF hφη
    rw [real_L2_eq_sqrt hF, real_L2_eq_sqrt hφη] at hpair
    refine hpair.trans ?_
    have h := mul_le_mul_of_nonneg_left (hφηnorm.trans hval) (Real.sqrt_nonneg (∫ x in U, F x ^ 2))
    refine h.trans ((show _ = (2 * Cs * Real.sqrt 2) * Real.sqrt (l * R) * (l * B) * N from
      by dsimp only [B]; ring).trans_le ?_)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hl.le (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  exact (add_le_add hfirst hsecond).trans_eq (by ring)

end IsotropicDrift.Foundations.DirichletCore
