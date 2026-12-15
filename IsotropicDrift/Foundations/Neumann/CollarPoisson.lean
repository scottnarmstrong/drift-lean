/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.ReciprocalTest
public import IsotropicDrift.Foundations.Neumann.DistributionPoisson

/-!
# Scalar Poisson equation across a round wall

The reciprocal-weight test gives an ordinary Poisson equation on the
whole collar. Its extra first-order term has bounded coefficients.
This supplies the scalar second-order regularity argument for the Neumann problem.
-/

@[expose] public section

open MeasureTheory PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

noncomputable section

variable {d : ℕ}

private theorem vecDot_smul_add (k m v : ℝ) (w X Y : Vec d) :
    vecDot (k • w) (m • X + v • Y) =
      (k * m) * vecDot w X + v * ((k : ℝ) * vecDot w Y) := by
  simp only [vecDot, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The source for the ordinary Poisson equation of the reflected function. -/
def collarPoissonSource (r a : ℝ) (b : Bool) (s : Vec d → ℝ) (G : Vec d → Vec d) (x : Vec d) : ℝ :=
  inverseWeight d r a b x * s x -
    reflectedWeight d r a b x * vecDot (G x) (inverseWeightGradient d r a b x)

/-- Normalize the scalar reflected equation with the reciprocal test.
The first-order correction comes from differentiating that test. -/
theorem isWeakPoissonOn_of_reflectedCoeff {r a : ℝ} (ha : 0 < a) (har : a < r) (b : Bool)
    (hb : Bornology.IsBounded (sphereCollar (d := d) r a))
    {w : H1Function (sphereCollar r a)} {s : Vec d → ℝ}
    (hs : MemLp s 2 (volumeOn (sphereCollar r a)))
    (hw : IsWeakDivergenceFormSolutionOn (reflectedCoeff d r a b) (sphereCollar r a) w s 0) :
    IsWeakPoissonOn w (collarPoissonSource r a b s w.grad) := by
  let U := sphereCollar (d := d) r a
  let k := reflectedWeight d r a b
  let m := inverseWeight d r a b
  let M := inverseWeightGradient d r a b
  intro φ
  obtain ⟨ψ, hψ, hψg⟩ := exists_h10_inverseWeight_test (ha.trans har) b φ hb
  have h₂ : IsWeakDivergenceFormL2SolutionOn (reflectedCoeff d r a b) U w s 0 :=
    ⟨⟨gradMemLpOn_reflectedCoeff_mulVec (b := b) ha w.gradMemL2, hs,
      fun _ => MemLp.zero⟩, fun φ => (hw φ).2⟩
  obtain ⟨ht, he⟩ := h₂.toH10SolutionOn ψ
  let a₁ := fun x => vecDot (w.grad x) (classicalGradient φ.toFun x)
  let a₂ := fun x => φ.toFun x * (k x * vecDot (w.grad x) (M x))
  let rhs := fun x => s x * (m x * φ.toFun x)
  have hF : (fun x => vecDot (matVecMul (reflectedCoeff d r a b x) (w.grad x))
      (ψ.toH1Function.grad x)) =ᵐ[volumeOn U] (fun x => a₁ x + a₂ x) := by
    filter_upwards [hψg, ae_reflectedWeight_mul_inverseWeight ha har b] with x hx hxm
    rw [matVecMul_reflectedCoeff, hx, vecDot_smul_add, hxm, one_mul]
  have hS : (fun x => s x * ψ.toH1Function.toFun x) =ᵐ[volumeOn U] rhs :=
    hψ.mono fun x hx => congrArg (s x * ·) hx
  have hA : Integrable a₁ (volumeOn U) :=
    integrableOn_vecDot_of_memVectorL2On w.gradMemL2 φ.grad_memVectorL2On
  have hSum : Integrable (fun x => a₁ x + a₂ x) (volumeOn U) := ht.flux_integrable.congr hF
  have hA₂ : Integrable a₂ (volumeOn U) := by
    have h := hSum.sub hA
    change Integrable (fun x => a₁ x + a₂ x - a₁ x) (volumeOn U) at h
    simpa only [add_sub_cancel_left] using h
  have hR : Integrable rhs (volumeOn U) := ht.source_integrable.congr hS
  have h0 : (∫ x in U, vecDot ((0 : Vec d → Vec d) x) (ψ.toH1Function.grad x)) = 0 := by
    simp [vecDot]
  rw [h0, sub_zero, integral_congr_ae hF, integral_congr_ae hS, integral_add hA hA₂] at he
  change (∫ x in U, a₁ x) = _
  rw [← eq_sub_iff_add_eq] at he
  rw [he, ← integral_sub hR hA₂]
  apply integral_congr_ae
  filter_upwards with x
  unfold rhs a₂ collarPoissonSource
  change s x * (m x * φ.toFun x) - φ.toFun x * (k x * vecDot (w.grad x) (M x)) = _
  ring

private theorem measurable_inverseWeight (r a : ℝ) (b : Bool) :
    Measurable (inverseWeight d r a b : Vec d → ℝ) :=
  (contDiff_inverseWeightPolynomial r).continuous.measurable.piecewise
    (isOpen_signedSphereSide b r a false).measurableSet measurable_const

private theorem measurable_inverseWeightGradient_apply (r a : ℝ) (b : Bool) (i : Fin d) :
    Measurable (fun x => inverseWeightGradient d r a b x i) := by
  have hc : Continuous (fun x => classicalGradient (inverseWeightPolynomial d r) x i) :=
    ((contDiff_inverseWeightPolynomial r).continuous_fderiv (by simp)).clm_apply continuous_const
  convert hc.measurable.indicator (isOpen_signedSphereSide b r a false).measurableSet using 1
  funext x
  by_cases hx : x ∈ signedSphereSide b r a false
  · simp only [inverseWeightGradient, indicator_of_mem hx]
  · simp only [inverseWeightGradient, indicator_of_notMem hx, Pi.zero_apply]

/-- The normalized source has the common integrability exponent of the
reflected source and gradient on every subset of the collar. -/
theorem memLp_collarPoissonSource {r a : ℝ} (ha : 0 < a) (b : Bool)
    {V : Set (Vec d)} (hV : MeasurableSet V) (hsub : V ⊆ sphereCollar r a)
    (hbound : Bornology.IsBounded V) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : Vec d → ℝ} {G : Vec d → Vec d}
    (hs : MemLp s p (volumeOn V)) (hG : GradMemLpOn V p G) :
    MemLp (collarPoissonSource r a b s G) p (volumeOn V) := by
  let : IsFiniteMeasure (volumeOn V) := isFiniteMeasure_restrict.mpr hbound.measure_lt_top.ne
  have hk : MemLp (reflectedWeight d r a b : Vec d → ℝ) ∞ (volumeOn V) := by
    refine MemLp.of_bound measurable_reflectedWeight.aestronglyMeasurable
      (max 1 ((r ^ 2 / a ^ 2) ^ (d - 2))) ?_
    filter_upwards [ae_restrict_mem hV] with x hx
    by_cases hSide : x ∈ signedSphereSide b r a false
    · rw [reflectedWeight_of_false hSide, Real.norm_eq_abs, inversionFactor, abs_of_nonneg
        (pow_nonneg (div_nonneg (sq_nonneg _) (vecNormSq_nonneg _)) _)]
      apply le_trans _ (le_max_right _ _)
      apply pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (vecNormSq_nonneg _))
      have hax : a < vecEuclideanNorm x := by simpa only [sub_zero] using (hsub hx).1
      rw [← vecEuclideanNorm_sq]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha)
        (pow_le_pow_left₀ ha.le hax.le 2)
    · rw [reflectedWeight, ite_eq_right hSide, Real.norm_eq_abs, abs_one]
      exact le_max_left _ _
  have hm : MemLp (inverseWeight d r a b : Vec d → ℝ) ∞ (volumeOn V) := by
    obtain ⟨B, hB⟩ := hbound.isCompact_closure.exists_bound_of_continuousOn
      (contDiff_inverseWeightPolynomial (d := d) r).continuous.continuousOn
    refine MemLp.of_bound (measurable_inverseWeight r a b).aestronglyMeasurable (max 1 B) ?_
    filter_upwards [ae_restrict_mem hV] with x hx
    by_cases hSide : x ∈ signedSphereSide b r a false
    · rw [inverseWeight, ite_eq_left hSide]
      exact (hB x (subset_closure hx)).trans (le_max_right _ _)
    · rw [inverseWeight, ite_eq_right hSide, Real.norm_eq_abs, abs_one]
      exact le_max_left _ _
  have hM (i : Fin d) : MemLp (fun x => inverseWeightGradient d r a b x i) ∞ (volumeOn V) := by
    have hc : Continuous (fun x => classicalGradient (inverseWeightPolynomial d r) x i) :=
      ((contDiff_inverseWeightPolynomial r).continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨B, hB⟩ := hbound.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    refine MemLp.of_bound (measurable_inverseWeightGradient_apply r a b i).aestronglyMeasurable
      (max 0 B) ?_
    filter_upwards [ae_restrict_mem hV] with x hx
    by_cases hSide : x ∈ signedSphereSide b r a false
    · rw [inverseWeightGradient, indicator_of_mem hSide]
      exact (hB x (subset_closure hx)).trans (le_max_right _ _)
    · rw [inverseWeightGradient, indicator_of_notMem hSide, Pi.zero_apply, norm_zero]
      exact le_max_left _ _
  have hPair : MemLp (fun x => vecDot (G x) (inverseWeightGradient d r a b x)) p (volumeOn V) := by
    unfold vecDot
    exact memLp_finsetSum _ fun i _ => (hG i).fun_mul (hM i)
  have hSource : MemLp (fun x => inverseWeight d r a b x * s x) p (volumeOn V) := by
    simpa only [mul_comm] using hs.fun_mul hm
  have hLower : MemLp (fun x => reflectedWeight d r a b x *
      vecDot (G x) (inverseWeightGradient d r a b x)) p (volumeOn V) := by
    simpa only [mul_comm] using hPair.fun_mul hk
  exact hSource.sub hLower

end
end IsotropicDrift.Foundations.Neumann
