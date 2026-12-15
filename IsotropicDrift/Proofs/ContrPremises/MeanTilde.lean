/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.Reference
public import IsotropicDrift.Foundations.CoarseGrainedMore.ExpectedMatrix
public import IsotropicDrift.Frozen.Defs.MatrixExcess
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionApplications
import IsotropicDrift.Foundations.CoarseGrainedMore.Excess
import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar

/-!
# The mean of the stopped tile matrices (`p.cstep#step4-mean`, Section 10)

`Ã(V) ≤ A(V) + 1_{V stopped} B_{σ_n}`, `E A(V) ≤ (1 + ε_{n+1}/64) B_{σ_{n+1}}` (Step 3),
`B_{σ_n} ≤ 2 B_{σ_{n+1}}` (Step 2) and `P[V stopped] ≤ ε_{n+1}/10³` give
`λ_max(E M̃(V)) ≤ 1 + ε_{n+1}/64 + ε_{n+1}/400`, where `M̃ = B_{σ_{n+1}}^{-1/2} Ã B_{σ_{n+1}}^{-1/2}`.
-/

public section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem quad_smul' (v : Vec2 d) (t : ℝ) (A : Mat2 d) :
    v ⬝ᵥ (t • A) *ᵥ v = t * (v ⬝ᵥ A *ᵥ v) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem quad_bSigma_nonneg' (v : Vec2 d) {σ : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ v ⬝ᵥ Construction.bSigma σ *ᵥ v := by
  rw [← Sum.elim_comp_inl_inr v]
  change 0 ≤ _ ⬝ᵥ Foundations.bSigma σ *ᵥ _
  rw [dotProduct_bSigma_mulVec]
  exact add_nonneg
    (mul_nonneg hσ (Finset.sum_nonneg fun i _ => mul_self_nonneg (v (Sum.inl i))))
    (mul_nonneg (inv_nonneg.mpr hσ) (Finset.sum_nonneg fun i _ => mul_self_nonneg (v (Sum.inr i))))

/-- **Loewner form of the mean bound** (Section 10). `hdom` is `Ã ≤ A + 1_{stopped} B_{σ_n}`. -/
theorem loewnerLE_mean_tilde {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {stopped : Set Ω} (hst : NullMeasurableSet stopped P)
    (At A : Ω → Mat2 d) (hIt : ∀ i j, Integrable (fun ω => At ω i j) P)
    (hI : ∀ i j, Integrable (fun ω => A ω i j) P)
    {σ σ' ε : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (hε : 0 ≤ ε)
    (hdom : ∀ᵐ ω ∂P, ∀ v : Vec2 d,
      v ⬝ᵥ At ω *ᵥ v ≤ v ⬝ᵥ A ω *ᵥ v + stopped.indicator (fun _ => v ⬝ᵥ Construction.bSigma σ *ᵥ v) ω)
    (hmean : LoewnerLE (expectedMatrix A P) ((1 + ε / 64) • (Construction.bSigma σ' : Mat2 d)))
    (hB : LoewnerLE (Construction.bSigma σ : Mat2 d) ((2 : ℝ) • (Construction.bSigma σ' : Mat2 d)))
    (hprob : P stopped ≤ ENNReal.ofReal (ε / 10 ^ 3)) :
    LoewnerLE (expectedMatrix At P) ((1 + ε / 64 + ε / 400) • (Construction.bSigma σ' : Mat2 d)) := by
  intro v
  let b := v ⬝ᵥ Construction.bSigma σ *ᵥ v
  let b' := v ⬝ᵥ Construction.bSigma σ' *ᵥ v
  have hb' : 0 ≤ b' := quad_bSigma_nonneg' v hσ'.le
  have hbb : b ≤ 2 * b' := (hB v).trans_eq (quad_smul' _ _ _)
  have hb : 0 ≤ b := quad_bSigma_nonneg' v hσ.le
  have hint (B : Ω → Mat2 d) (h : ∀ i j, Integrable (fun ω => B ω i j) P) :
      Integrable (fun ω => v ⬝ᵥ B ω *ᵥ v) P := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((h i j).mul_const (v j)).const_mul (v i)
  have hi : Integrable (stopped.indicator (fun _ : Ω => b)) P :=
    (integrable_const b).indicator₀ hst
  have hmono := integral_mono_ae (hint At hIt) ((hint A hI).add hi)
    (hdom.mono fun ω h => h v)
  change _ ≤ ∫ ω, (v ⬝ᵥ A ω *ᵥ v + stopped.indicator (fun _ : Ω => b) ω) ∂P at hmono
  rw [integral_add (hint A hI) hi] at hmono
  have hind : ∫ ω, stopped.indicator (fun _ : Ω => b) ω ∂P = (P stopped).toReal * b := by
    rw [integral_indicator₀ hst, integral_const, Measure.real, Measure.restrict_apply_univ,
      smul_eq_mul]
  have hδ : (P stopped).toReal ≤ ε / 10 ^ 3 := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
    rwa [ENNReal.toReal_ofReal (by positivity)] at hh
  rw [quad_smul', quadratic_expectedMatrix At hIt]
  have hm := (hmean v).trans_eq (quad_smul' _ _ _)
  rw [quadratic_expectedMatrix A hI] at hm
  rw [hind] at hmono
  have h1 : (P stopped).toReal * b ≤ ε / 10 ^ 3 * (2 * b') :=
    mul_le_mul hδ hbb hb (by positivity)
  have h2 : ε / 10 ^ 3 * (2 * b') ≤ ε / 400 * b' := by
    nlinarith only [mul_nonneg hε hb']
  linarith only [hmono, hm, h1, h2]

/-- **The mean excess of the normalized stopped matrices** (Section 10): for symmetric `Ã`,
`λ_max(E M̃) ≤ 1 + ε/64 + ε/400`. -/
theorem lambdaMax_mean_tilde_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {stopped : Set Ω} (hst : NullMeasurableSet stopped P)
    (At A : Ω → Mat2 d) (hsymm : ∀ ω, (At ω).IsSymm)
    (hIt : ∀ i j, Integrable (fun ω => At ω i j) P)
    (hI : ∀ i j, Integrable (fun ω => A ω i j) P)
    {σ σ' ε : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (hε : 0 ≤ ε)
    (hdom : ∀ᵐ ω ∂P, ∀ v : Vec2 d,
      v ⬝ᵥ At ω *ᵥ v ≤ v ⬝ᵥ A ω *ᵥ v + stopped.indicator (fun _ => v ⬝ᵥ Construction.bSigma σ *ᵥ v) ω)
    (hmean : LoewnerLE (expectedMatrix A P) ((1 + ε / 64) • (Construction.bSigma σ' : Mat2 d)))
    (hB : LoewnerLE (Construction.bSigma σ : Mat2 d) ((2 : ℝ) • (Construction.bSigma σ' : Mat2 d)))
    (hprob : P stopped ≤ ENNReal.ofReal (ε / 10 ^ 3)) :
    lambdaMax (bSigmaInvSqrt σ' * expectedMatrix At P * bSigmaInvSqrt σ') ≤
      1 + ε / 64 + ε / 400 := by
  have hL := loewnerLE_mean_tilde P hst At A hIt hI hσ hσ' hε hdom hmean hB hprob
  have hsym : (expectedMatrix At P).IsSymm := by
    ext i j
    simp only [transpose_apply, expectedMatrix, of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      have := congrFun (congrFun (hsymm ω).eq i) j
      simpa only [transpose_apply] using this)
  have hx : 0 ≤ ε / 64 + ε / 400 := by positivity
  have hex : matrixExcess (expectedMatrix At P) σ' ≤ ε / 64 + ε / 400 := by
    apply (matrixExcess_le_iff hsym hσ' hx).mpr
    apply posSemidef_of_quadratic
    · rw [Matrix.IsSymm, transpose_sub, transpose_smul, (Foundations.isSymm_bSigma σ').eq, hsym.eq]
    · intro v
      rw [sub_mulVec, dotProduct_sub, sub_nonneg]
      have := hL v
      rwa [show (1 + (ε / 64 + ε / 400)) = 1 + ε / 64 + ε / 400 by ring]
  unfold matrixExcess at hex
  linarith only [(le_max_left _ _).trans hex]

end IsotropicDrift.Construction

end
