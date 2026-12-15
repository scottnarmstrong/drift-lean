/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.PairComparison
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration

/-! # The paired spatial variance identity

The paper, Section 10.
Only the two spatial means enter the cross term. Their independence suffices
to compute its expectation.
-/

public section

open MeasureTheory ProbabilityTheory PDE

namespace IsotropicDrift.Foundations.ContractionClaim

private theorem integral_cross_eq {d : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F G : X → Vec d}
    (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hG : ∀ i, Integrable (fun x => G x i) μ)
    (hI : ∀ i, Integrable (fun x => F x i * G x i) μ)
    (h : ∀ i, (∫ x, F x i * G x i ∂μ) = (∫ x, F x i ∂μ) * ∫ x, G x i ∂μ) :
    (∫ x, vecDot (F x) (G x) ∂μ) = vecDot (∫ x, F x ∂μ) (∫ x, G x ∂μ) := by
  simp only [vecDot, integral_finsetSum _ (fun i _ => hI i), h, eval_integral hF, eval_integral hG]

/-- Expansion of the double spatial average in the paper for a fixed realization. -/
theorem integral_pair_sq_eq {d : ℕ} {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    {μ : Measure X} {μ' : Measure X'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {Y : X → Vec d} {Y' : X' → Vec d}
    (hY : ∀ i, MemLp (fun x => Y x i) 2 μ) (hY' : ∀ i, MemLp (fun x => Y' x i) 2 μ') :
    (∫ z, vecEuclideanNorm (Y z.1 - Y' z.2) ^ 2 ∂μ.prod μ') =
      (∫ x, vecEuclideanNorm (Y x) ^ 2 ∂μ) + (∫ y, vecEuclideanNorm (Y' y) ^ 2 ∂μ') -
        2 * vecDot (∫ x, Y x ∂μ) (∫ y, Y' y ∂μ') := by
  have hlinear i := (hY i).integrable (by norm_num)
  have hlinear' i := (hY' i).integrable (by norm_num)
  have hI (i : Fin d) := (hlinear i).mul_prod (hlinear' i)
  have hx : Integrable (fun x => vecNormSq (Y x)) μ := by
    simp only [vecNormSq_eq_sum_sq]
    exact integrable_finsetSum _ fun i _ => (hY i).integrable_sq
  have hy : Integrable (fun y => vecNormSq (Y' y)) μ' := by
    simp only [vecNormSq_eq_sum_sq]
    exact integrable_finsetSum _ fun i _ => (hY' i).integrable_sq
  have hxy : Integrable (fun z : X × X' => vecDot (Y z.1) (Y' z.2)) (μ.prod μ') :=
    integrable_finsetSum _ fun i _ => hI i
  have hab (z : X × X') :
      vecNormSq (Y z.1 - Y' z.2) = vecNormSq (Y z.1) + vecNormSq (Y' z.2) -
        2 * vecDot (Y z.1) (Y' z.2) := by
    simp only [vecNormSq_eq_sum_sq, vecDot, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [vecEuclideanNorm_sq, hab]
  have hsub := integral_sub ((hx.comp_fst μ').add (hy.comp_snd μ)) (hxy.const_mul (2 : ℝ))
  simp only [Pi.add_apply] at hsub
  rw [hsub, integral_add (hx.comp_fst μ') (hy.comp_snd μ), integral_const_mul]
  have hfst : (∫ z : X × X', vecNormSq (Y z.1) ∂μ.prod μ') =
      ∫ x, vecNormSq (Y x) ∂μ := by rw [integral_fun_fst (fun x => vecNormSq (Y x)), probReal_univ, one_smul]
  have hsnd : (∫ z : X × X', vecNormSq (Y' z.2) ∂μ.prod μ') =
      ∫ y, vecNormSq (Y' y) ∂μ' := by rw [integral_fun_snd (fun x => vecNormSq (Y' x)), probReal_univ, one_smul]
  rw [hfst, hsnd]
  congr 2
  have heq := integral_cross_eq (fun i => (hlinear i).comp_fst μ')
    (fun i => (hlinear' i).comp_snd μ) hI (fun i => by
      rw [integral_prod_mul (fun x => Y x i) (fun x => Y' x i),
        integral_fun_fst (fun x => Y x i), integral_fun_snd (fun x => Y' x i),
        probReal_univ, probReal_univ, one_smul, one_smul])
  rw [integral_fun_fst Y, integral_fun_snd Y', probReal_univ, probReal_univ, one_smul,
    one_smul] at heq
  exact heq

/-- The expectation identity in the paper. The two energies have the same
expectation and the two spatial means are independent with a common mean. -/
theorem expected_pair_variance {d : ℕ} {Ω X X' : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace X'] {ν : Measure Ω} {μ : Measure X} {μ' : Measure X'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (Y : Ω → X → Vec d) (Y' : Ω → X' → Vec d)
    (hY : ∀ w i, MemLp (fun x => Y w x i) 2 μ)
    (hY' : ∀ w i, MemLp (fun x => Y' w x i) 2 μ') :
    let M := fun w => ∫ x, Y w x ∂μ
    let M' := fun w => ∫ x, Y' w x ∂μ'
    let E := fun w => ∫ x, vecEuclideanNorm (Y w x) ^ 2 ∂μ
    let E' := fun w => ∫ x, vecEuclideanNorm (Y' w x) ^ 2 ∂μ'
    let P := fun w => ∫ z, vecEuclideanNorm (Y w z.1 - Y' w z.2) ^ 2 ∂μ.prod μ'
    Integrable M ν → Integrable M' ν → M ⟂ᵢ[ν] M' →
    (∫ w, M' w ∂ν) = (∫ w, M w ∂ν) →
    Integrable E ν → Integrable E' ν → (∫ w, E' w ∂ν) = (∫ w, E w ∂ν) →
    Integrable P ν ∧
    (∫ w, E w ∂ν) = (1 / 2 : ℝ) * (∫ w, P w ∂ν) +
      vecEuclideanNorm (∫ w, M w ∂ν) ^ 2 := by
  intro M M' E E' P hM hM' hind hMmean hE hE' hEmean
  have hP (w : Ω) : P w = E w + E' w - 2 * vecDot (M w) (M' w) :=
    integral_pair_sq_eq (hY w) (hY' w)
  have hinde (i : Fin d) : IndepFun (fun w => M w i) (fun w => M' w i) ν :=
    hind.comp (measurable_pi_apply i) (measurable_pi_apply i)
  have hMi (i : Fin d) : Integrable (fun w => M w i) ν :=
    (integrable_pi_iff.mp hM) i
  have hMi' (i : Fin d) : Integrable (fun w => M' w i) ν :=
    (integrable_pi_iff.mp hM') i
  have hab (i : Fin d) : Integrable (fun w => M w i * M' w i) ν :=
    (hinde i).integrable_mul (hMi i) (hMi' i)
  have hD : Integrable (fun w => vecDot (M w) (M' w)) ν :=
    integrable_finsetSum _ fun i _ => hab i
  have hc := integral_cross_eq hMi hMi' hab (fun i =>
    (hinde i).integral_fun_mul_eq_mul_integral (hMi i).aestronglyMeasurable (hMi' i).aestronglyMeasurable)
  change (∫ w, vecDot (M w) (M' w) ∂ν) = _ at hc
  rw [hMmean, ← vecNormSq, ← vecEuclideanNorm_sq] at hc
  have hP' : P = fun w => E w + E' w - 2 * vecDot (M w) (M' w) := funext hP
  rw [hP']
  refine ⟨(hE.add hE').sub (hD.const_mul _), ?_⟩
  have hsub := integral_sub (hE.add hE') (hD.const_mul (2 : ℝ))
  simp only [Pi.add_apply] at hsub
  rw [hsub, integral_add hE hE', integral_const_mul, hc, hEmean]
  ring

end IsotropicDrift.Foundations.ContractionClaim

end
