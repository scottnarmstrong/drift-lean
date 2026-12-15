/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# An increment bound from second moments

If two nonnegative random variables have second moments at most `25`, differ by at most
`a` times the first one off an event `W`, then the mean of their difference is at most
`13 a + 10 √P(W)`.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem integral_indicator_mul_le [IsProbabilityMeasure P] {F : Ω → ℝ} {W : Set Ω}
    (hW : MeasurableSet W) (hF0 : ∀ ω, 0 ≤ F ω) (hF : MemLp F 2 P) {c : ℝ}
    (hc : ∫ ω, F ω ^ 2 ∂P ≤ c) :
    ∫ ω, W.indicator F ω ∂P ≤ Real.sqrt c * Real.sqrt (P.real W) := by
  have h1 : ∫ ω, W.indicator F ω ∂P = ∫ ω, F ω * W.indicator (fun _ => (1 : ℝ)) ω ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ W <;> simp [h]
  have hg : MemLp (W.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal 2) P := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact (memLp_const (1 : ℝ)).indicator hW
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (p := 2) (q := 2)
    (Real.HolderConjugate.two_two) (Filter.Eventually.of_forall hF0)
    (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    (by rw [show ENNReal.ofReal 2 = 2 by simp]; exact hF) hg
  rw [h1]
  refine hH.trans (mul_le_mul ?_ ?_ ?_ (Real.sqrt_nonneg _))
  · rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_sqrt ?_
    simpa only [Real.rpow_two] using hc
  · rw [← Real.sqrt_eq_rpow]
    refine le_of_eq (congrArg Real.sqrt ?_)
    have : ∀ ω, (W.indicator (fun _ => (1 : ℝ)) ω) ^ (2 : ℝ) = W.indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      by_cases h : ω ∈ W <;> simp [h]
    simp only [this]
    rw [integral_indicator_const (1 : ℝ) hW]
    simp only [smul_eq_mul, mul_one]
  · apply Real.rpow_nonneg
    exact integral_nonneg fun ω => Real.rpow_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) ω) _

/-- Mean of the increment of two densities with bounded second moments. -/
theorem integral_abs_sub_le [IsProbabilityMeasure P] {A B : Ω → ℝ} {W : Set Ω}
    (hW : NullMeasurableSet W P) (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω)
    (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hA25 : ∫ ω, A ω ^ 2 ∂P ≤ 25) (hB25 : ∫ ω, B ω ^ 2 ∂P ≤ 25) {a : ℝ} (ha : 0 ≤ a)
    (hoff : ∀ ω, ω ∉ W → |B ω - A ω| ≤ a * A ω) :
    Integrable (fun ω => |B ω - A ω|) P ∧
      ∫ ω, |B ω - A ω| ∂P ≤ 13 * a + 10 * Real.sqrt (P.real W) := by
  obtain ⟨W', hWW', hW'm, hW'ae⟩ := hW.exists_measurable_superset_ae_eq
  have hAi : Integrable A P := hA.integrable one_le_two
  have hBi : Integrable B P := hB.integrable one_le_two
  have hA2i : Integrable (fun ω => A ω ^ 2) P := hA.integrable_sq
  have hB2i : Integrable (fun ω => B ω ^ 2) P := hB.integrable_sq
  have hdi : Integrable (fun ω => |B ω - A ω|) P := (hBi.sub hAi).abs
  refine ⟨hdi, ?_⟩
  let F : Ω → ℝ := fun ω => A ω + B ω
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => add_nonneg (hA0 ω) (hB0 ω)
  have hF : MemLp F 2 P := hA.add hB
  have hFi : Integrable F P := hAi.add hBi
  have hF2 : ∫ ω, F ω ^ 2 ∂P ≤ 100 := by
    have h2i : Integrable (fun ω => F ω ^ 2) P := hF.integrable_sq
    calc
      _ ≤ ∫ ω, (2 * A ω ^ 2 + 2 * B ω ^ 2) ∂P := by
        refine integral_mono h2i ((hA2i.const_mul 2).add (hB2i.const_mul 2)) fun ω => ?_
        change (A ω + B ω) ^ 2 ≤ _
        nlinarith only [sq_nonneg (A ω - B ω)]
      _ = 2 * ∫ ω, A ω ^ 2 ∂P + 2 * ∫ ω, B ω ^ 2 ∂P := by
        rw [integral_add (hA2i.const_mul 2) (hB2i.const_mul 2), integral_const_mul,
          integral_const_mul]
      _ ≤ 100 := by linarith only [hA25, hB25]
  have hInd : ∫ ω, W'.indicator F ω ∂P ≤ 10 * Real.sqrt (P.real W) := by
    have h := integral_indicator_mul_le hW'm hF0 hF hF2
    have hs : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hP : P.real W' = P.real W := by
      rw [Measure.real, Measure.real, measure_congr hW'ae]
    rwa [hs, hP] at h
  have hAint : ∫ ω, A ω ∂P ≤ 13 := by
    have h : ∫ ω, A ω ∂P ≤ ∫ ω, (1 / 2 + A ω ^ 2 / 2) ∂P :=
      integral_mono hAi ((integrable_const _).add (hA2i.div_const 2)) fun ω => by
        nlinarith only [sq_nonneg (A ω - 1)]
    rw [integral_add (integrable_const _) (hA2i.div_const 2), integral_const,
      integral_div] at h
    simp only [probReal_univ, smul_eq_mul, one_mul] at h
    linarith only [h, hA25]
  have hIndi : Integrable (W'.indicator F) P := hFi.indicator hW'm
  calc
    _ ≤ ∫ ω, (a * A ω + W'.indicator F ω) ∂P := by
      refine integral_mono hdi ((hAi.const_mul a).add hIndi) fun ω => ?_
      by_cases h : ω ∈ W'
      · have : |B ω - A ω| ≤ A ω + B ω := by
          rw [abs_le]
          constructor <;> linarith only [hA0 ω, hB0 ω]
        simp only [Set.indicator_of_mem h]
        nlinarith only [this, mul_nonneg ha (hA0 ω)]
      · simp only [Set.indicator_of_notMem h]
        have := hoff ω (fun hw => h (hWW' hw))
        linarith only [this]
    _ = a * ∫ ω, A ω ∂P + ∫ ω, W'.indicator F ω ∂P := by
      rw [integral_add (hAi.const_mul a) hIndi, integral_const_mul]
    _ ≤ 13 * a + 10 * Real.sqrt (P.real W) := by
      nlinarith only [hAint, hInd, ha]

end IsotropicDrift.Construction

end
