/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.BallZeroBoundary
public import IsotropicDrift.Foundations.NewtonGreen.GreenLoadRegularity
public import PDEFoundation.PDE.WeakDivergenceForm
public import EllipticRegularity.Ch4.GreenDecay.DirichletEnergy
public import PDEFoundation.Monotonicity.ACF.WeightedWeakSub

/-! # Ball Green representation of the zero-boundary Poisson solve

Section 9 of an earlier version. The Sobolev solution uses the
pointwise Green integral and the corresponding Green gradient pairing.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem exists_h10_of_memH10 {B : Set (Vec d)} (hB : IsOpen B) (u : H1Function B)
    (hu : MemH10 B u.toFun) : ∃ v : H10Function B, v.toH1Function = u := by
  obtain ⟨v, hv⟩ := hu
  have hloc (w : H1Function B) (i : Fin d) :
      LocallyIntegrableOn (fun x => w.grad x i) B volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((w.gradMemL2 i).locallyIntegrable (by norm_num))
  have hag (i : Fin d) :
      (fun x => v.toH1Function.grad x i) =ᵐ[volumeOn B] (fun x => u.grad x i) := by
    have hw := v.toH1Function.hasWeakGradient i
    rw [hv] at hw
    exact HasWeakPartialDerivOn.ae_eq hB (hloc _ i) (hloc _ i) hw (u.hasWeakGradient i)
  refine ⟨{
    toH1Function := u
    approx := v.approx
    approx_smooth := v.approx_smooth
    approx_hasCompactSupport := v.approx_hasCompactSupport
    approx_support_subset := v.approx_support_subset
    tendsto_approx := ?_
    tendsto_approx_grad := ?_ }, rfl⟩
  · rw [← hv]
    exact v.tendsto_approx
  · intro i
    refine (v.tendsto_approx_grad i).congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hag i] with x hx
    rw [hx]

private theorem grad_pair_eq_neg_laplacian {c : Vec d} {R : ℝ}
    (u : H1Function (euclideanBall c R)) (φ : WeakTestFunction (euclideanBall c R)) :
    (∫ x in euclideanBall c R, vecDot (u.grad x) (φ.grad x)) =
      ∫ x in euclideanBall c R, u.toFun x * (-euclideanCoordLaplacian φ.toFun x) := by
  let B := euclideanBall c R
  let T (i : Fin d) := euclideanCoordDeriv i φ.toFun
  let D (i : Fin d) := euclideanCoordDeriv i (T i)
  have hs (i : Fin d) : tsupport (T i) ⊆ B :=
    (tsupport_euclideanCoordDeriv_subset_tsupport i φ.toFun).trans φ.tsupport_subset
  have ht (i : Fin d) : MemL2On B (D i) := by
    have hi := (contDiff_euclideanCoordDeriv (contDiff_euclideanCoordDeriv φ.contDiff i) i).continuous
    have hc := hasCompactSupport_euclideanCoordDeriv
      (hasCompactSupport_euclideanCoordDeriv φ.hasCompactSupport i) i
    exact (hi.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hleft (i : Fin d) : IntegrableOn (fun x => u.grad x i * T i x) B :=
    integrableOn_mul_of_memL2On (u.gradMemL2 i) (φ.grad_memVectorL2On i)
  have hright (i : Fin d) := integrableOn_mul_of_memL2On u.memL2 (ht i)
  have hi (i : Fin d) : (∫ x in B, u.toFun x * D i x) = -∫ x in B, u.grad x i * T i x :=
    u.hasWeakGradient i (T i) (contDiff_euclideanCoordDeriv φ.contDiff i)
      (hasCompactSupport_euclideanCoordDeriv φ.hasCompactSupport i) (hs i)
  change (∫ x in B, ∑ i : Fin d, u.grad x i * T i x) =
    ∫ x in B, u.toFun x * -(∑ i : Fin d, D i x)
  simp_rw [mul_neg, Finset.mul_sum, integral_neg]
  rw [integral_finsetSum _ (fun i _ => hleft i), integral_finsetSum _ (fun i _ => hright i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hi, neg_neg]

private theorem restricted_load_memL2 (hd : 3 ≤ d) {c : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) {f : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict (euclideanBall c (θ * R)))) :
    MemL2On (euclideanBall c R) ((euclideanBall c (θ * R)).indicator f) := by
  let S := euclideanBall c (θ * R)
  let : IsFiniteMeasure (volume.restrict S) := ⟨by simpa [S] using
    (volume_euclideanBall_ne_top c (mul_nonneg hθ.le hR.le)).lt_top⟩
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (d : ℝ)) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ((memLp_indicator_iff_restrict (measurableSet_euclideanBall c (θ * R))).2
    (hf.mono_exponent h₂)).mono_measure Measure.restrict_le_self

/-- The Dirichlet solution for a scalar load on a strictly interior ball has the
Green integral as its value and the Green derivative pairing as its weak gradient. -/
theorem exists_ballGreen_h10_solution (hd : 3 ≤ d) {c : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) {f : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict (euclideanBall c (θ * R)))) :
    ∃ u : H10Function (euclideanBall c R),
      u.toH1Function.toFun = ballGreenPotential c R θ f ∧
      u.toH1Function.grad = (fun x i => ballGreenGradientPotential c R θ f i x) ∧
      IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
        u.toH1Function ((euclideanBall c (θ * R)).indicator f) 0 := by
  let B := euclideanBall c R
  let S := euclideanBall c (θ * R)
  let u := ballGreenToH1 hd hR hθ hθ' hf
  let : IsFiniteMeasure (volume.restrict S) := ⟨by simpa [S] using
    (volume_euclideanBall_ne_top c (mul_nonneg hθ.le hR.le)).lt_top⟩
  have hP : 1 ≤ ENNReal.ofReal (2 * (d : ℝ)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (green_holder_exponents hd).lt.le
  have hfi : IntegrableOn f S := hf.integrable hP
  have hS : S ⊆ B := (euclideanBall_subset_euclideanClosedBall _ _).trans
    (euclideanClosedBall_source_subset hR hθ hθ')
  have hmem := memH10_of_zero_on_sphere hR u
    (fun x hx => continuousWithinAt_ballGreenPotential_sphere hd hR hθ hθ' hx hfi)
    (fun x hx => ballGreenPotential_eq_zero_on_sphere hR hx f)
  obtain ⟨v, hv⟩ := exists_h10_of_memH10 (isOpen_euclideanBall c R) u hmem
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [hv]
    rfl
  · rw [hv]
    rfl
  · rw [hv]
    apply IsWeakDivergenceFormL2SolutionOn.toH10SolutionOn
    have hmat (z : Vec d) : matVecMul (1 : Mat d) z = z := Matrix.one_mulVec z
    refine {
      flux_memL2 := fun i => ?_
      source_memL2 := restricted_load_memL2 hd hR hθ hf
      forcing_memL2 := fun _ => MemLp.zero
      identity := fun φ => ?_ }
    · simpa only [hmat] using u.gradMemL2 i
    · have hzero (z : Vec d) : vecDot 0 z = 0 := by
        simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      simp only [hmat, Pi.zero_apply, hzero, integral_zero, sub_zero]
      rw [grad_pair_eq_neg_laplacian]
      change (∫ x in B, ballGreenPotential c R θ f x * (-euclideanCoordLaplacian φ.toFun x)) = _
      rw [integral_ballGreenPotential_neg_laplacian hd hR hθ hθ' hfi
        φ.contDiff φ.hasCompactSupport φ.tsupport_subset]
      rw [show (fun x => S.indicator f x * φ x) = S.indicator (fun x => f x * φ x) by
        funext x
        by_cases hx : x ∈ S <;> simp [hx], integral_indicator (measurableSet_euclideanBall c (θ * R)),
        Measure.restrict_restrict_of_subset hS]

/-- Every zero-boundary weak solve with this load agrees almost everywhere with
the Green integral and its gradient pairing. -/
theorem ae_eq_ballGreen_h10_solution (hd : 3 ≤ d) {c : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) {f : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict (euclideanBall c (θ * R))))
    (v : H10Function (euclideanBall c R))
    (hv : IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
      v.toH1Function ((euclideanBall c (θ * R)).indicator f) 0) :
    v.toH1Function.toFun =ᵐ[volumeOn (euclideanBall c R)] ballGreenPotential c R θ f ∧
      v.toH1Function.grad =ᵐ[volumeOn (euclideanBall c R)]
        (fun x i => ballGreenGradientPotential c R θ f i x) := by
  obtain ⟨u, hu, hg, hweak⟩ := exists_ballGreen_h10_solution hd hR hθ hθ' hf
  have heq := Ch4GreenDecay.dirichlet_unique_of_poincare
    (Λ := 1) (b := fun _ : Vec d => (1 : Mat d)) (P := (2 * R) ^ 2)
    (v := v) (w := u) (measurableSet_euclideanBall c R)
    (h10_setIntegral_sq_le_four_mul_radius_sq_setIntegral_vecNormSq_grad_on_euclideanBall
      (by omega : 0 < d) hR) (fun _ _ => aemeasurable_const)
    (fun _ _ => isEllipticMatrix_one) hv hweak
  rw [hu, hg] at heq
  exact heq

end

end IsotropicDrift.Foundations.NewtonGreen
