/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineL2

/-!
# Uniform (L^2) bounds for time truncations

The Fourier bound controls all bounded time multipliers at once. A
lower time cutoff inserts the indicator of the corresponding interval
as one such multiplier.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- A bounded time multiplier gives an integrable weight on any
measurable subinterval of the unit time interval. -/
theorem integrableOn_timeWeight {T : Set ℝ} (hT : MeasurableSet T)
    (hsub : T ⊆ Ioc 0 1) {a : ℝ → ℝ} (ha : Measurable a)
    (ha₁ : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) :
    IntegrableOn a T := by
  have hfin : volume T ≠ ⊤ := ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono hsub)
  change Integrable a (volume.restrict T)
  have hc : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict T) :=
    integrableOn_const (μ := volume) hfin
  refine hc.mono' ha.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hT] with s hs
  simpa only [Real.norm_eq_abs] using ha₁ s (hsub hs)

/-- Restricting time integration to a measurable subset of the unit
time interval amounts to inserting its indicator into the multiplier. -/
theorem affineAverage_eq_timeIndicator {d : ℕ} {T : Set ℝ}
    (hT : MeasurableSet T) (hsub : T ⊆ Ioc 0 1)
    (a : ℝ → ℝ) (f θ : Vec d → ℝ) :
    affineAverage T a f θ = affineAverage (Ioc 0 1) (T.indicator a) f θ := by
  funext x
  unfold affineAverage
  have he := setIntegral_indicator (s := Ioc (0 : ℝ) 1) (f := fun s =>
    a s * ∫ z, affineDensity f θ s x z) (μ := volume) hT
  rw [inter_eq_right.mpr hsub] at he
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  dsimp only
  by_cases hs : s ∈ T
  · rw [indicator_of_mem hs, indicator_of_mem hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_mul]

/-- The derivative bound of the affine average is uniform over lower
time cutoffs. -/
theorem exists_eLpNorm_classicalGradient_timeTruncation_L2 {d : ℕ}
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (i : Fin d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f →
      HasCompactSupport f → ∀ {a : ℝ → ℝ}, Measurable a →
      (∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) → ∀ {ε : ℝ}, 0 < ε →
        eLpNorm (fun x => classicalGradient (affineAverage (Ioc ε 1) a f θ) x i) 2 volume ≤
          C * (eLpNorm f 2 volume + eLpNorm f 1 volume) := by
  obtain ⟨C, hC, h⟩ := eLpNorm_classicalGradient_affineAverage_Ioc_le hθ hθc i
  refine ⟨C, hC, ?_⟩
  intro f hf hfc a ha ha₁ ε hε
  rw [affineAverage_eq_timeIndicator measurableSet_Ioc (Ioc_subset_Ioc_left hε.le)]
  have hm := ha.indicator (s := Ioc ε 1) measurableSet_Ioc
  have hb (s : ℝ) (hs : s ∈ Ioc 0 1) : |(Ioc ε 1).indicator a s| ≤ 1 := by
    by_cases ht : s ∈ Ioc ε 1
    · rw [indicator_of_mem ht]
      exact ha₁ s hs
    · rw [indicator_of_notMem ht, abs_zero]
      exact zero_le_one
  exact h hm (integrableOn_timeWeight measurableSet_Ioc Subset.rfl hm hb) hb hf hfc

end IsotropicDrift.Foundations.Bogovskii
