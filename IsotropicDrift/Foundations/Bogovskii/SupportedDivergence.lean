/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SupportedExtension
public import PDEFoundation.Sobolev.ClassicalGradient
import PDEFoundation.Sobolev.WeakDerivative
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Ambient divergence for a supported Sobolev representative

The zero extension has the same weak derivative inside
the solve domain and a vanishing derivative outside it.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- A diagonal weak-gradient identity for a zero-trace field gives
the ambient distributional equation after literal zero extension. -/
theorem integral_vecDot_indicator_classicalGradient_of_supported_divergence
    {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hU : IsOpen U) (w : Fin d → W1pFunction U p)
    (hA : ∀ i, (w i).HasSupportedSmoothApproximation) {f : Vec d → ℝ}
    (hf : ∀ᵐ x ∂volumeOn U, ∑ i, (w i).grad x i = f x)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ x, vecDot (U.indicator (fun y i => w i y) x) (classicalGradient φ x)) =
      -(∫ x in U, f x * φ x) := by
  let : p.HolderConjugate p.conjExponent :=
    ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)
  choose v hv hval hgrad using fun i =>
    exists_zeroExtend_supported isOpen_univ hU (subset_univ U) (w i) (hA i)
  let ψ : WeakTestFunction (univ : Set (Vec d)) := ⟨φ, hφ, hφc, subset_univ _⟩
  have hval' (i : Fin d) (x : Vec d) : U.indicator (fun y i => w i y) x i = v i x := by
    rw [hval i]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      rfl
  have htest (i : Fin d) :
      (∫ x, v i x * classicalGradient φ x i) = -(∫ x in U, (w i).grad x i * φ x) := by
    have H := (hasWeakPartialDerivOn_iff_forall_testFunction.mp ((v i).hasWeakGradient i)) ψ
    have he : (fun x => (v i).grad x i * φ x) = U.indicator (fun x => (w i).grad x i * φ x) := by
      funext x
      have he := congrFun (hgrad i) x
      change (v i).grad x i * φ x = _
      rw [he]
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
        change 0 * _ = _
        rw [zero_mul]
    simpa only [ψ, WeakTestFunction.partialDeriv, classicalGradient_apply, Measure.restrict_univ,
      he, integral_indicator hU.measurableSet] using H
  have hLeft (i : Fin d) : Integrable (fun x => v i x * classicalGradient φ x i) := by
    have hvp : MemLp (v i) p volume := by
      have H := (v i).memLp
      change MemLp (v i) p (volume.restrict univ) at H
      simpa only [Measure.restrict_univ] using H
    have hgp : MemLp (fun x => classicalGradient φ x i) p.conjExponent volume :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) (basisVec i))
    exact hvp.integrable_mul hgp
  have hRight (i : Fin d) : IntegrableOn (fun x => (w i).grad x i * φ x) U :=
    ((w i).gradMemLp i).integrable_mul (q := p.conjExponent) ((hφ.continuous.memLp_of_hasCompactSupport hφc).restrict U)
  have hEq : (∫ x in U, f x * φ x) = ∫ x in U, ∑ i, (w i).grad x i * φ x := by
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [← hx, Finset.sum_mul]
  simp_rw [vecDot, hval']
  rw [integral_finsetSum _ (fun i _ => hLeft i), hEq, integral_finsetSum _ (fun i _ => hRight i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => htest i)

end IsotropicDrift.Foundations.Bogovskii
