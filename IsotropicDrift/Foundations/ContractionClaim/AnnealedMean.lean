/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import PDEFoundation.Measure.EuclideanVectorIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Linarith

/-! # The expected weighted mean

The expectation estimate at Section 10.
The realization-wise premise is the bound supplied by the paper.
-/

public section

open MeasureTheory PDE

namespace IsotropicDrift.Foundations.ContractionClaim

private theorem integral_sqrt_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {E : Ω → ℝ}
    (hE : Integrable E ν) (he : ∀ w, 0 ≤ E w) :
    Integrable (fun w => Real.sqrt (E w)) ν ∧
      (∫ w, Real.sqrt (E w) ∂ν) ≤ Real.sqrt (∫ w, E w ∂ν) := by
  let f := fun w => Real.sqrt (E w)
  have hf₂ : Integrable (fun w => f w ^ 2) ν := by
    simpa only [f, Real.sq_sqrt (he _)] using hE
  have hfM : MemLp f 2 ν := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hE.aestronglyMeasurable)).mpr hf₂
  have hf : Integrable f ν := hfM.integrable (by norm_num)
  refine ⟨hf, ?_⟩
  let m := ∫ w, f w ∂ν
  have hm : 0 ≤ m := integral_nonneg fun _ => Real.sqrt_nonneg _
  have h : 0 ≤ ∫ w, (f w - m) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hEq : (fun w => (f w - m) ^ 2) = fun w => f w ^ 2 - (2 * m) * f w + m ^ 2 :=
    funext fun _ => by ring
  have hadd := integral_add (hf₂.sub (hf.const_mul (2 * m))) (integrable_const (μ := ν) (m ^ 2))
  simp only [Pi.sub_apply] at hadd
  rw [hEq, hadd, integral_sub hf₂ (hf.const_mul (2 * m)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  change 0 ≤ (∫ w, f w ^ 2 ∂ν) - (2 * m) * m + m ^ 2 at h
  apply (sq_le_sq₀ hm (Real.sqrt_nonneg _)).1
  rw [Real.sq_sqrt (integral_nonneg he)]
  have hI : (∫ w, f w ^ 2 ∂ν) = ∫ w, E w ∂ν := integral_congr_ae
    (Filter.Eventually.of_forall fun w => Real.sq_sqrt (he w))
  rw [hI] at h
  nlinarith only [h]

/-- This bounds the squared expected weighted mean by the squared mean of
the unweighted gradient and the expected square energy times the current error. -/
theorem expected_weighted_mean_sq_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {M G : Ω → Vec d} {E : Ω → ℝ}
    {ξ σ D T : ℝ} {p : Vec d} (hp : vecEuclideanNorm p = 1)
    (hξ : 0 ≤ ξ) (hM : Integrable M ν) (hG : Integrable G ν)
    (hE : Integrable E ν) (he : ∀ w, 0 ≤ E w)
    (hcurrent : ∀ᵐ w ∂ν, vecEuclideanNorm (M w - G w) ≤ Real.sqrt ξ * Real.sqrt (E w))
    (hEmean : (∫ w, E w ∂ν) = σ / 2 * D)
    (hGmean : (∫ w, G w ∂ν) = (1 / 2 * (T - D)) • p) :
    vecEuclideanNorm (∫ w, M w ∂ν) ^ 2 ≤ 1 / 2 * (T - D) ^ 2 + σ * ξ * D := by
  obtain ⟨hR, hRle⟩ := integral_sqrt_le hE he
  have hcoord (i : Fin d) : Integrable (fun w => (M w - G w) i) ν :=
    (integrable_pi_iff.mp (hM.sub hG)) i
  have hv := vecEuclideanNorm_integral_le_integral_vecEuclideanNorm
    (fun w => M w - G w) hcoord
  have hEq : (fun i => ∫ w, (M w - G w) i ∂ν) =
      (∫ w, M w ∂ν) - ∫ w, G w ∂ν := by
    rw [← integral_sub hM hG]
    funext i
    exact (eval_integral hcoord i).symm
  rw [hEq] at hv
  have hm := integral_mono_ae (integrable_vecEuclideanNorm_of_coord _ hcoord)
    (hR.const_mul (Real.sqrt ξ)) hcurrent
  rw [integral_const_mul] at hm
  have hdiff := hv.trans (hm.trans (mul_le_mul_of_nonneg_left hRle (Real.sqrt_nonneg _)))
  have hsq := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hdiff 2
  rw [mul_pow, Real.sq_sqrt hξ, Real.sq_sqrt (integral_nonneg he), hEmean, hGmean] at hsq
  let a := ∫ w, M w ∂ν
  let b := (1 / 2 * (T - D)) • p
  have ha := vecEuclideanNorm_add_le (a - b) b
  rw [sub_add_cancel] at ha
  have h := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) ha 2
  have hs : (vecEuclideanNorm (a - b) + vecEuclideanNorm b) ^ 2 ≤
      2 * (vecEuclideanNorm (a - b) ^ 2 + vecEuclideanNorm b ^ 2) := by
    nlinarith only [sq_nonneg (vecEuclideanNorm (a - b) - vecEuclideanNorm b)]
  have hb : vecEuclideanNorm b ^ 2 = (1 / 2 * (T - D)) ^ 2 := by
    dsimp only [b]
    rw [vecEuclideanNorm_smul, hp, mul_one, sq_abs]
  have h' := h.trans hs
  rw [hb] at h'
  change vecEuclideanNorm (a - b) ^ 2 ≤ ξ * (σ / 2 * D) at hsq
  change vecEuclideanNorm a ^ 2 ≤ _
  nlinarith only [h', hsq]

end IsotropicDrift.Foundations.ContractionClaim

end
