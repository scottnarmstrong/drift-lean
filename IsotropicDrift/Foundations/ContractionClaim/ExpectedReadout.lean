/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.MinimizerReadout
public import IsotropicDrift.Foundations.Deficit.Field
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Expected readouts for a fixed family of minimizers

The paper, Section 10.
This version of the two field identities uses the same minimizing pair
as the gluing identity and exposes integrability of the readouts.
-/

public section

open MeasureTheory Matrix PDE
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations.ContractionClaim

open PoincareForms

private theorem lower_scalar_apply {d : ℕ} (a b m σ : ℝ) (p : Vec d) (i : Fin d) :
    (scalarBlocks a b m *ᵥ Sum.elim p (σ • p)) (Sum.inr i) = (m + σ * b) * p i := by
  simp only [scalarBlocks, fromBlocks_mulVec, Sum.elim_inr, Sum.elim_comp_inl,
    Sum.elim_comp_inr, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The two normalized expected field identities and the adjoint
equation for the actual minimizing doubled field. -/
theorem expected_minimizer_readout {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (w : Vec d) {L σ : ℝ} (hL : 0 < L)
    (hσ : 0 < σ) (p : Vec d) (hp : vecEuclideanNorm p = 1) (transposed : Bool)
    (c : Ω → Vec d → Mat d)
    (hc : ∀ ω, IsCGData (cube w L) (c ω))
    (hint : ∀ i j, Integrable (fun ω => coarseGrainedMatrix (cube w L) (c ω) (hc ω) i j) ν)
    {a b m : ℝ}
    (hmean : expectedMatrix (fun ω => coarseGrainedMatrix (cube w L) (c ω) (hc ω)) ν =
      scalarBlocks a b m)
    (φ : Ω → H10Function (cube w L)) (g : Ω → Vec d → Vec d) :
    let U := cube w L
    let cι := fun ω => deficitCoefficient transposed (c ω)
    let q := σ • p
    let Y := fun ω x => weightedAdjointGradient (cι ω x) (p + (φ ω).grad x) (q + g ω x)
    let E := fun ω => integralAverage U (fun x => vecEuclideanNorm (Y ω x) ^ 2)
    let D := deficit a b m σ (deficitSign transposed)
    (∀ ω, IsSolenoidalZero U (g ω) ∧ IsLeast (cgEnergies U (cι ω) p q)
      (cgEnergy U (cι ω) (fun x => p + (φ ω).grad x) (fun x => q + g ω x))) →
    Integrable E ν ∧ (∫ ω, E ω ∂ν) = σ / 2 * D ∧ 0 ≤ D ∧
    ∃ v : Ω → H1Function U,
      (∀ ω (ψ : H10Function U), ∫ x in U, vecDot ((cι ω x)ᵀ *ᵥ (v ω).grad x) (ψ.grad x) = 0) ∧
      (∀ ω, ∀ᵐ x ∂volume.restrict U, Y ω x = CFC.sqrt (symmPart (c ω x)) *ᵥ (v ω).grad x) ∧
      Integrable (fun ω => vectorIntegralAverage U (v ω).grad) ν ∧
      (∫ ω, vectorIntegralAverage U (v ω).grad ∂ν) = (1 / 2 * (deficitT a b σ - D)) • p := by
  intro U cι q Y E D hmin
  let A := fun ω => coarseGrainedMatrix U (c ω) (hc ω)
  have hA (ω) : IsCoarseGrained U (c ω) (A ω) :=
    (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec (hc ω)).1
  obtain ⟨Aι, hAι, hIAι, hAιmean⟩ := exists_deficitCoefficient_matrix hA hint hmean transposed
  have hEll (ω : Ω) : ∃ μ M : ℝ, EllipticOn U (cι ω) μ M := by
    obtain ⟨_, _, μ, M, he⟩ := isCGData_iff_exists_ellipticOn.mp (hc ω)
    obtain ⟨M', he'⟩ := he.deficitCoefficient transposed
    exact ⟨μ, M', he'⟩
  let P := Sum.elim p q
  have hU := isOpenBoundedConvexDomain_cube w L
  have hUb := hU.isBoundedDomain.isBounded
  have hne : U.Nonempty := ⟨w, center_mem_cube w hL⟩
  have hv (ω : Ω) : ∃ v : H1Function U,
      (∀ ψ : H10Function U, ∫ x in U, vecDot ((cι ω x)ᵀ *ᵥ v.grad x) (ψ.grad x) = 0) ∧
      (∀ᵐ x ∂volume.restrict U, Y ω x = CFC.sqrt (symmPart (cι ω x)) *ᵥ v.grad x) ∧
      4 * E ω = P ⬝ᵥ (Aι ω *ᵥ P) - 2 * (p ⬝ᵥ q) ∧
      (∀ i, vectorIntegralAverage U v.grad i = (p i - (Aι ω *ᵥ P) (Sum.inr i)) / 2) := by
    obtain ⟨μ, M, he⟩ := hEll ω
    exact exists_adjoint_potential_readout hU.isOpen hUb hU.convex hne he (hAι ω)
      p q (φ ω) (hmin ω).1 (hmin ω).2
  choose v hsol hY hE hG using hv
  have hYs (ω : Ω) : ∀ᵐ x ∂volume.restrict U,
      Y ω x = CFC.sqrt (symmPart (c ω x)) *ᵥ (v ω).grad x := by
    simpa only [cι, symmPart_deficitCoefficient] using hY ω
  have hd : p ⬝ᵥ q = σ := by
    change p ⬝ᵥ (σ • p) = _
    rw [dotProduct_smul, smul_eq_mul, show p ⬝ᵥ p = 1 by
      change vecNormSq p = 1
      rw [← vecEuclideanNorm_sq, hp, one_pow], mul_one]
  have hE' (ω : Ω) : E ω = (P ⬝ᵥ (Aι ω *ᵥ P) - 2 * σ) * (4 : ℝ)⁻¹ := by
    have h := hE ω
    change 4 * E ω = P ⬝ᵥ (Aι ω *ᵥ P) - 2 * (p ⬝ᵥ q) at h
    rw [hd] at h
    norm_num
    linarith only [h]
  obtain ⟨hQi, hQ⟩ := expectedMatrix_quad hIAι P
  have hEi : Integrable E ν := by
    rw [funext hE']
    exact (hQi.sub (integrable_const _)).mul_const _
  have hEv : (∫ ω, E ω ∂ν) = σ / 2 * D := by
    simp_rw [hE']
    rw [integral_mul_const, integral_sub hQi (integrable_const _), integral_const,
      probReal_univ, one_smul, hQ, hAιmean, scalarBlocks_balanced_quad hσ hp]
    change (2 * σ * (1 + D) - 2 * σ) * (4 : ℝ)⁻¹ = _
    ring
  have hD : 0 ≤ D := by
    have h : 0 ≤ ∫ ω, E ω ∂ν := integral_nonneg fun ω =>
      integralAverage_nonneg hU.isOpen.measurableSet fun _ _ => sq_nonneg _
    rw [hEv] at h
    exact nonneg_of_mul_nonneg_right h (half_pos hσ)
  refine ⟨hEi, hEv, hD, v, hsol, hYs, ?_, ?_⟩
  · apply integrable_pi_iff.2
    intro i
    change Integrable (fun ω => vectorIntegralAverage U (v ω).grad i) ν
    simp_rw [fun ω => hG ω i, div_eq_mul_inv _ (2 : ℝ)]
    exact ((integrable_const _).sub (integrable_mulVec_apply hIAι P (Sum.inr i))).mul_const _
  · have hi (i : Fin d) :
        Integrable (fun ω => vectorIntegralAverage U (v ω).grad i) ν := by
      simp_rw [fun ω => hG ω i, div_eq_mul_inv _ (2 : ℝ)]
      exact ((integrable_const _).sub (integrable_mulVec_apply hIAι P (Sum.inr i))).mul_const _
    ext i
    rw [eval_integral hi]
    simp_rw [fun ω => hG ω i, div_eq_mul_inv _ (2 : ℝ)]
    rw [integral_mul_const, integral_sub (integrable_const _) (integrable_mulVec_apply hIAι P _),
      integral_const, probReal_univ, one_smul, expectedMatrix_mulVec_apply hIAι, hAιmean,
      lower_scalar_apply]
    simp only [Pi.smul_apply, smul_eq_mul, D, deficit, deficitT]
    ring

end IsotropicDrift.Foundations.ContractionClaim

end
