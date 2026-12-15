/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.AttachmentCutoff
public import IsotropicDrift.Foundations.DeRham.BogovskiiValues
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Solenoidal splitting across an overlap

In the patching step, multiplying by a cutoff produces the scalar divergence (grad χ)·J.
A compactly supported current in the overlap with this divergence
cancels the errors from both cutoff pieces.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The scalar cutoff divergence of a solenoidal current. -/
@[expose] noncomputable def cutoffDivergence {d : ℕ} (χ : Vec d → ℝ) (J : Vec d → Vec d)
    (x : Vec d) : ℝ :=
  ∑ i, J x i * fderiv ℝ χ x (basisVec i)

/-- Multiplication is supported where both its factors are supported. -/
theorem tsupport_smul_field_subset {d : ℕ} (χ : Vec d → ℝ) (J : Vec d → Vec d) :
    tsupport (fun x => χ x • J x) ⊆ tsupport J ∩ tsupport χ := by
  apply closure_minimal _ (isClosed_closure.inter isClosed_closure)
  intro x hx
  refine ⟨subset_tsupport J ?_, subset_tsupport χ ?_⟩
  · intro h
    apply hx
    change χ x • J x = 0
    rw [h, smul_zero]
  · intro h
    apply hx
    change χ x • J x = 0
    rw [h, zero_smul]

/-- Only the support of the current and the gradient of the cutoff can
contribute to the error. -/
theorem tsupport_cutoffDivergence_subset {d : ℕ} (χ : Vec d → ℝ) (J : Vec d → Vec d) :
    tsupport (cutoffDivergence χ J) ⊆ tsupport J ∩ tsupport (fderiv ℝ χ) := by
  apply closure_minimal _ (isClosed_closure.inter isClosed_closure)
  intro x hx
  refine ⟨subset_tsupport J ?_, subset_tsupport (fderiv ℝ χ) ?_⟩
  · intro h
    apply hx
    simp only [cutoffDivergence, h, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · intro h
    apply hx
    simp only [cutoffDivergence, h, zero_apply, mul_zero, Finset.sum_const_zero]

/-- Quantitative cutoff estimates, with constants depending only on the
smooth compactly supported cutoff. -/
theorem exists_eLpNorm_cutoff_fields_le {d : ℕ} {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∃ C₁ C₂ : ℝ≥0∞, C₁ < ⊤ ∧ C₂ < ⊤ ∧ ∀ {J : Vec d → Vec d} (_hJ : Measurable J) (p : ℝ≥0∞),
      eLpNorm (fun x => vecEuclideanNorm (χ x • J x)) p volume ≤
        C₁ * eLpNorm (fun x => vecEuclideanNorm (J x)) p volume ∧
      eLpNorm (fun x => vecEuclideanNorm ((1 - χ x) • J x)) p volume ≤
        (1 + C₁) * eLpNorm (fun x => vecEuclideanNorm (J x)) p volume ∧
      eLpNorm (cutoffDivergence χ J) p volume ≤
        C₂ * eLpNorm (fun x => vecEuclideanNorm (J x)) p volume := by
  classical
  obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hDi (i : Fin d) : Continuous (fun x => fderiv ℝ χ x (basisVec i)) :=
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  choose N hN using fun i => (hDi i).bounded_above_of_compact_support (hχc.fderiv_apply ℝ (basisVec i))
  have hN₀ (i : Fin d) : 0 ≤ N i := (norm_nonneg _).trans (hN i 0)
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal (∑ i, N i), ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top, ?_⟩
  intro J hJ p
  have hχm : Measurable χ := hχ.continuous.measurable
  have hnorm (a : Vec d → ℝ) (ha : Measurable a) :
      Measurable (fun x => vecEuclideanNorm (a x • J x)) := continuous_vecEuclideanNorm.measurable.comp (ha.smul hJ)
  refine ⟨eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hnorm χ hχm).aestronglyMeasurable ?_ p, ?_, ?_⟩
  · exact ae_of_all _ fun x => by
      rw [vecEuclideanNorm_smul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (vecEuclideanNorm_nonneg _)),
        Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hM x)
        (vecEuclideanNorm_nonneg _)
  · rw [show (1 : ℝ≥0∞) + ENNReal.ofReal M = ENNReal.ofReal (1 + M) by rw [ENNReal.ofReal_add zero_le_one hM₀, ENNReal.ofReal_one]]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hnorm _ (measurable_const.sub hχm)).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖vecEuclideanNorm ((1 - χ x) • J x)‖ ≤ (1 + M) * ‖vecEuclideanNorm (J x)‖
      rw [vecEuclideanNorm_smul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (vecEuclideanNorm_nonneg _)),
        Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (vecEuclideanNorm_nonneg _)
      exact (abs_sub _ _).trans (by simpa only [abs_one, Real.norm_eq_abs] using add_le_add_right (hM x) 1)
  · have hm : Measurable (cutoffDivergence χ J) := by
      unfold cutoffDivergence
      exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hJ).mul (hDi i).measurable
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, mul_comm (N i)]
      exact mul_le_mul (abs_apply_le_vecEuclideanNorm _ _)
        (by simpa only [Real.norm_eq_abs] using hN i x) (abs_nonneg _) (vecEuclideanNorm_nonneg _)

/-- The compact cutoff error has zero integral on a solenoidal current. -/
theorem integral_cutoffDivergence_eq_zero {d : ℕ} {χ : Vec d → ℝ} {J : Vec d → Vec d}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hJ : is_solenoidal J) :
    (∫ x, cutoffDivergence χ J x) = 0 :=
  hJ ⟨χ, hχ, hχc, subset_univ _⟩

/-- The two corrected pieces are solenoidal, and their sum is the
original current. -/
theorem corrected_cutoff_fields_solenoidal {d : ℕ} {χ : Vec d → ℝ}
    {J V : Vec d → Vec d} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hJ : is_solenoidal J)
    (hJl : ∀ i, LocallyIntegrable (fun x => J x i) volume)
    (hVl : ∀ i, LocallyIntegrable (fun x => V x i) volume)
    (hV : has_divergence V (cutoffDivergence χ J)) :
    is_solenoidal (fun x => χ x • J x - V x) ∧
    is_solenoidal (fun x => (1 - χ x) • J x + V x) := by
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have ht (Q : Vec d → Vec d) (hQ : ∀ i, LocallyIntegrable (fun x => Q x i) volume)
      (φ : WeakTestFunction (univ : Set (Vec d))) :
      Integrable (fun x => ∑ i, Q x i * φ.partialDeriv i x) := by
    apply integrable_finsetSum
    intro i _
    exact (hQ i).integrable_smul_right_of_hasCompactSupport
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (φ.hasCompactSupport.fderiv_apply ℝ (basisVec i))
  have hA (φ : WeakTestFunction (univ : Set (Vec d))) :
      (∫ x, ∑ i, (χ x • J x) i * φ.partialDeriv i x) =
        -(∫ x, cutoffDivergence χ J x * φ x) := by
    let ψ : WeakTestFunction (univ : Set (Vec d)) :=
      ⟨fun x => χ x * φ x, hχ.mul φ.contDiff, φ.hasCompactSupport.mul_left, subset_univ _⟩
    have hχJ (i : Fin d) : LocallyIntegrable (fun x => (χ x • J x) i) volume := by
      simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using LocallyIntegrable.continuous_mul hχ.continuous (hJl i)
    have hD : LocallyIntegrable (cutoffDivergence χ J) volume := by
      unfold cutoffDivergence
      apply locallyIntegrable_finsetSum
      intro i _
      exact LocallyIntegrable.mul_continuous ((hχ₁.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hJl i)
    have he (x : Vec d) : (∑ i, J x i * ψ.partialDeriv i x) =
        (∑ i, (χ x • J x) i * φ.partialDeriv i x) + cutoffDivergence χ J x * φ x := by
      unfold cutoffDivergence
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change J x i * fderiv ℝ (χ * φ.toFun) x (basisVec i) = _
      rw [fderiv_mul (hχ₁.differentiable one_ne_zero x)
        (φ.contDiff.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul, Pi.smul_apply, WeakTestFunction.partialDeriv]
      ring
    have hh := hJ ψ
    simp_rw [he] at hh
    have htest : Integrable (fun x => cutoffDivergence χ J x * φ x) :=
      hD.integrable_smul_right_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
    rw [integral_add (ht _ hχJ φ) htest] at hh
    linarith
  have h₁ : is_solenoidal (fun x => χ x • J x - V x) := by
    intro φ
    have hχJ (i : Fin d) : LocallyIntegrable (fun x => (χ x • J x) i) volume := by
      simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using LocallyIntegrable.continuous_mul hχ.continuous (hJl i)
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [integral_sub (ht _ hχJ φ) (ht _ hVl φ), hA φ, hV φ, sub_self]
  refine ⟨h₁, ?_⟩
  have h₁l (i : Fin d) : LocallyIntegrable (fun x => (χ x • J x - V x) i) volume := by
    change LocallyIntegrable ((fun x => χ x * J x i) - fun x => V x i) volume
    exact (LocallyIntegrable.continuous_mul hχ.continuous (hJl i)).sub (hVl i)
  intro φ
  have he (x : Vec d) : (1 - χ x) • J x + V x = J x - (χ x • J x - V x) := by
    rw [sub_smul, one_smul]
    abel
  have hs (x : Vec d) : (∑ i, ((1 - χ x) • J x + V x) i * φ.partialDeriv i x) =
      (∑ i, J x i * φ.partialDeriv i x) - ∑ i, (χ x • J x - V x) i * φ.partialDeriv i x := by
    rw [he, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact sub_mul _ _ _
  simp_rw [hs]
  rw [integral_sub (ht _ hJl φ) (ht _ h₁l φ), hJ φ, h₁ φ, sub_self]

/-- The Euclidean Lp norm of vector fields satisfies the triangle inequality. -/
theorem eLpNorm_vec_add_le {d : ℕ} {J V : Vec d → Vec d} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hJ : Measurable J) (hV : Measurable V) :
    eLpNorm (fun x => vecEuclideanNorm (J x + V x)) q volume ≤
      eLpNorm (fun x => vecEuclideanNorm (J x)) q volume +
      eLpNorm (fun x => vecEuclideanNorm (V x)) q volume := by
  refine (eLpNorm_mono_ae_real (g := (fun x => vecEuclideanNorm (J x)) +
    (fun x => vecEuclideanNorm (V x)))
    (continuous_vecEuclideanNorm.measurable.comp (hJ.add hV)).aestronglyMeasurable ?_).trans
    (eLpNorm_add_le hq)
  exact ae_of_all _ fun x => by
    change ‖vecEuclideanNorm (J x + V x)‖ ≤ vecEuclideanNorm (J x) + vecEuclideanNorm (V x)
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact vecEuclideanNorm_add_le _ _

end IsotropicDrift.Foundations.DeRham
