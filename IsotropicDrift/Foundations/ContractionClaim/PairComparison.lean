/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! # Comparison of a pair of child fields

The five differences inserted in the pointwise estimate at
Section 10, integrated against the two
probability measures of the spatial averages.
-/

public section

open MeasureTheory PDE

namespace IsotropicDrift.Foundations.ContractionClaim

private theorem sq_add_five_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (a - e), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
    sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]

private theorem sq_norm_sub_le_five {d : ℕ} (u a g g' b v : Vec d) {L : ℝ}
    (h : vecEuclideanNorm (g - g') ≤ L) :
    vecEuclideanNorm (u - v) ^ 2 ≤
      5 * (vecEuclideanNorm (u - a) ^ 2 + vecEuclideanNorm (a - g) ^ 2 + L ^ 2 +
        vecEuclideanNorm (b - g') ^ 2 + vecEuclideanNorm (v - b) ^ 2) := by
  have ht : vecEuclideanNorm (u - v) ≤
      vecEuclideanNorm (u - a) + vecEuclideanNorm (a - g) + L +
        vecEuclideanNorm (b - g') + vecEuclideanNorm (v - b) := calc
    _ = vecEuclideanNorm (u - a + (a - g) + (g - g') + (g' - b) + (b - v)) := by
      congr 1
      abel
    _ ≤ _ := by
      have h₁ := vecEuclideanNorm_add_le (u - a) (a - g)
      have h₂ := vecEuclideanNorm_add_le (u - a + (a - g)) (g - g')
      have h₃ := vecEuclideanNorm_add_le (u - a + (a - g) + (g - g')) (g' - b)
      have h₄ := vecEuclideanNorm_add_le (u - a + (a - g) + (g - g') + (g' - b)) (b - v)
      rw [vecEuclideanNorm_sub_comm g' b] at h₃
      rw [vecEuclideanNorm_sub_comm b v] at h₄
      linarith only [h, h₁, h₂, h₃, h₄]
  exact (pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) ht 2).trans (sq_add_five_le _ _ _ _ _)

private theorem integrable_vecEuclideanNorm_sub_sq {d : ℕ} {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {Y Z : X → Vec d}
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    Integrable (fun x => vecEuclideanNorm (Y x - Z x) ^ 2) μ := by
  simp only [vecEuclideanNorm_sq, vecNormSq_eq_sum_sq]
  exact integrable_finsetSum _ fun i _ =>
    ((LipschitzWith.eval (α := fun _ : Fin d => ℝ) i).comp_memLp rfl (hY.sub hZ)).integrable_sq

/-- The integral of the squared difference of the two child fields is bounded by
five times the sum of the gluing errors, the approximation errors, and the
uniform bound squared for the middle difference. -/
theorem integral_pair_sq_le {d : ℕ} {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    {μ : Measure X} {μ' : Measure X'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {Y A G : X → Vec d} {Y' A' G' : X' → Vec d} {L : ℝ}
    (hY : MemLp Y 2 μ) (hA : MemLp A 2 μ) (hG : MemLp G 2 μ)
    (hY' : MemLp Y' 2 μ') (hA' : MemLp A' 2 μ') (hG' : MemLp G' 2 μ')
    (hmid : ∀ᵐ z ∂μ.prod μ', vecEuclideanNorm (G z.1 - G' z.2) ≤ L) :
    (∫ z, vecEuclideanNorm (Y z.1 - Y' z.2) ^ 2 ∂μ.prod μ') ≤
      5 * ((∫ x, vecEuclideanNorm (Y x - A x) ^ 2 ∂μ) +
        (∫ x, vecEuclideanNorm (A x - G x) ^ 2 ∂μ) + L ^ 2 +
        (∫ x, vecEuclideanNorm (A' x - G' x) ^ 2 ∂μ') +
        (∫ x, vecEuclideanNorm (Y' x - A' x) ^ 2 ∂μ')) := by
  let f₁ := fun x => vecEuclideanNorm (Y x - A x) ^ 2
  let f₂ := fun x => vecEuclideanNorm (A x - G x) ^ 2
  let f₃ := fun x => vecEuclideanNorm (A' x - G' x) ^ 2
  let f₄ := fun x => vecEuclideanNorm (Y' x - A' x) ^ 2
  have h₁ : Integrable f₁ μ := integrable_vecEuclideanNorm_sub_sq hY hA
  have h₂ : Integrable f₂ μ := integrable_vecEuclideanNorm_sub_sq hA hG
  have h₃ : Integrable f₃ μ' := integrable_vecEuclideanNorm_sub_sq hA' hG'
  have h₄ : Integrable f₄ μ' := integrable_vecEuclideanNorm_sub_sq hY' hA'
  have hm₁ : MeasurePreserving Prod.fst (μ.prod μ') μ := measurePreserving_fst
  have hm₂ : MeasurePreserving Prod.snd (μ.prod μ') μ' := measurePreserving_snd
  have i₁ := h₁.comp_fst μ'
  have i₂ := h₂.comp_fst μ'
  have i₃ := h₃.comp_snd μ
  have i₄ := h₄.comp_snd μ
  have ic : Integrable (fun _ : X × X' => L ^ 2) (μ.prod μ') := integrable_const _
  have hYi := integrable_vecEuclideanNorm_sub_sq
    (hY.comp_measurePreserving hm₁) (hY'.comp_measurePreserving hm₂)
  have hsum := integral_mono_ae hYi ((((i₁.add i₂).add ic).add i₃).add i₄ |>.const_mul 5)
    (hmid.mono fun z hz => sq_norm_sub_le_five (Y z.1) (A z.1) (G z.1)
      (G' z.2) (A' z.2) (Y' z.2) hz)
  rw [integral_const_mul, integral_add' (((i₁.add i₂).add ic).add i₃) i₄,
    integral_add' ((i₁.add i₂).add ic) i₃, integral_add' (i₁.add i₂) ic,
    integral_add' i₁ i₂, integral_const, probReal_univ, one_smul] at hsum
  simp only [integral_fun_fst, integral_fun_snd, probReal_univ, one_smul] at hsum
  exact hsum

end IsotropicDrift.Foundations.ContractionClaim

end
