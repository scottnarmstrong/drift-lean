/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Foundations.GradientCore.ObstacleVolume
import IsotropicDrift.Foundations.GoodLambda.MaximalLevel

/-! # The volume fraction in the harmonic approximation -/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

/-- The volume estimate of Section 8, expressed as a
fraction in [0,1] for use in p.harmonic (Section 8). -/
theorem obstacle_dilate_fraction (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (hSep : 0 ≤ K.rSep) (hα : 1 < α) :
    ∃ N : ℕ, ∀ (S : ScaleParameters K α), N ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (x : Vec d) (s η ρ v : ℝ), 0 < s → 0 ≤ η → η ≤ 1 → 4 ≤ ρ → 0 ≤ v →
      Summable (fun j : ℕ => S.r j ^ (-((d : ℝ) * K.tau α / 8))) →
      (∑' j : ℕ, S.r j ^ (-((d : ℝ) * K.tau α / 8))) ≤ v →
      ∀ I : Finset (LBall d), IsRescaledList H (cRad d * cAttach d) (↑I : Set (LBall d)) →
      (∀ A ∈ I, A.radius ≤ η * s ∧ (A.ball ∩ eBall x (2 * s)).Nonempty) →
      (∀ A ∈ I, ∀ B ∈ I, A ≠ B → A.label.generation = B.label.generation →
        ρ * (A.radius + B.radius) ≤ vecEuclideanNorm (A.center - B.center)) →
      ∃ ω : ℝ, 0 ≤ ω ∧ ω ≤ 1 ∧ ω ≤ η ^ d + (45 / 4 * ρ⁻¹) ^ d + v ∧
        volume (eBall x (1.6 * s) ∩ ⋃ A ∈ I, eBall A.center (1.5 * A.radius)) ≤
          ENNReal.ofReal ω * volume (eBall x (1.6 * s)) := by
  obtain ⟨N, hN⟩ := obstacle_dilate_volume_le hd hSep hα
  refine ⟨N, ?_⟩
  intro S hS n H hH x s η ρ v hs hη hη₁ hρ hv hsum htail I hI hmeet hsep
  let b := eBall x (1.6 * s)
  let U := b ∩ ⋃ A ∈ I, eBall A.center (1.5 * A.radius)
  let T : ℝ := η ^ d + (45 / 4 * ρ⁻¹) ^ d + v
  have hρ₀ : 0 < ρ := (by norm_num : (0 : ℝ) < 4).trans_le hρ
  have htop := hN S hS n H hH x s η ρ v hs hη₁ hρ hv hsum htail I hI hmeet hsep
  change volume U ≤ _ at htop
  have h₁ : 0 ≤ (15 * η / 16 : ℝ) ^ d := pow_nonneg (by positivity) d
  have h₂ : 0 ≤ (45 / (4 * ρ) : ℝ) ^ d := pow_nonneg (by positivity) d
  have hT : 0 ≤ T := add_nonneg (add_nonneg (pow_nonneg hη d) (by positivity)) hv
  have hscalar : (15 * η / 16 : ℝ) ^ d + (45 / (4 * ρ) : ℝ) ^ d + v ≤ T := by
    dsimp only [T]
    rw [show (45 / (4 * ρ) : ℝ) = 45 / 4 * ρ⁻¹ by ring]
    have hη' : 15 * η / 16 ≤ η := by linarith only [hη]
    gcongr
  have hupper : volume U ≤ ENNReal.ofReal T * volume b := by
    rw [← ENNReal.ofReal_add h₁ h₂, ← ENNReal.ofReal_add (add_nonneg h₁ h₂) hv] at htop
    exact htop.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hscalar) _)
  have hsub : volume U ≤ volume b := measure_mono inter_subset_left
  refine ⟨min 1 T, le_min zero_le_one hT, min_le_left _ _, min_le_right _ _, ?_⟩
  rcases le_total T 1 with h | h
  · simpa only [min_eq_right h] using hupper
  · simpa only [min_eq_left h, ENNReal.ofReal_one, one_mul] using hsub

end IsotropicDrift.Foundations.GradientCore

end
