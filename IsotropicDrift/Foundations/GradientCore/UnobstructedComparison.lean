/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.HarmonicComparison
public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Foundations.GradientCore.ObstacleFraction

/-! # Applying the harmonic approximation on unobstructed scales -/

public section

open PDE MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.GradientCore

open Construction

variable {d : ℕ}

private theorem etaExt_le_one (hd : 3 ≤ d) : etaExt d ≤ 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hs : 1 ≤ Real.sqrt (d : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd'
  have hrad : 1 ≤ cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  have hz : 1 ≤ cZero d := by
    unfold cZero
    calc
      1 = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg
        (mul_le_mul_of_nonneg (mul_le_mul_of_nonneg (by norm_num) hs (by norm_num)
          (by norm_num)) (by norm_num) (by norm_num) (by positivity)) hrad (by norm_num)
        (by positivity)
  unfold etaExt
  apply inv_le_one_of_one_le₀
  calc
    1 = 1 * 1 * 1 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg
      (mul_le_mul_of_nonneg (by norm_num) hs (by norm_num) (by norm_num)) hz (by norm_num)
      (by positivity)

/-- The harmonic comparison e.grad.harm (Section 8).
The list consists of the nonsubsumed balls meeting B_(2s) of the fixed
obstacle K. Its rescaling and separation are from Section 7 and Section 8.
The remaining analytic input is the local instance of p.harmonic
(Section 8), at contrast 2 c_eff. -/
theorem harmonic_comparison_unobstructed (hd : 3 ≤ d) (Cₕ : ℝ) (hCₕ : 0 ≤ Cₕ) :
    ∃ Cᵦ : ℝ, 0 ≤ Cᵦ ∧
    ∀ {D : DimensionalConstants d} {α : ℝ}, 0 ≤ D.rSep → 1 < α →
    ∃ N₀ : ℕ, ∀ (S : ScaleParameters D α), N₀ ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (K Z : Set (Vec d)) (a : Vec d → Mat d) (x : Vec d) (s η ρ v : ℝ),
        MeasurableSet K → MeasurableSet Z → 0 < s → 0 ≤ η → η ≤ etaExt d → 4 ≤ ρ → 0 ≤ v →
        Summable (fun j : ℕ => S.r j ^ (-((d : ℝ) * D.tau α / 8))) →
        (∑' j : ℕ, S.r j ^ (-((d : ℝ) * D.tau α / 8))) ≤ v →
        IsNearIdentityOff D.cEff (eBall x (4 * s)) K a →
        eBall x (4 * s) \ K ⊆ Z →
        (∀ᵐ y ∂volume.restrict (eBall x (4 * s)), y ∈ Z → ∀ ξ,
          (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a y)) ξ)) →
        ∀ I : Finset (LBall d),
          IsRescaledList H (cRad d * cAttach d) (↑I : Set (LBall d)) →
          (∀ A ∈ I, A.radius ≤ η * s ∧ (A.ball ∩ eBall x (2 * s)).Nonempty) →
          (∀ A ∈ I, ∀ B ∈ I, A ≠ B → A.label.generation = B.label.generation →
            ρ * (A.radius + B.radius) ≤ vecEuclideanNorm (A.center - B.center)) →
          (∀ ω : ℝ, 0 ≤ ω → ω ≤ 1 →
            volume (eBall x (1.6 * s) ∩ ⋃ A ∈ I, eBall A.center (1.5 * A.radius)) ≤
              ENNReal.ofReal ω * volume (eBall x (1.6 * s)) →
            ∀ h : H1Function (eBall x (4 * s)),
              (∀ φ : H10Function (eBall x (4 * s)), ∫ y in eBall x (4 * s),
                vecDot (matVecMul (a y) (h.grad y)) (φ.grad y) = 0) →
              ∃ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
                let W := eBall x (1.55 * s)
                let N := (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator Kᶜ h.grad)).toReal
                ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
                (∀ y ∈ W, euclideanCoordLaplacian g y = 0) ∧
                (∀ y ∈ W, Dg y = fun i => euclideanCoordDeriv i g y) ∧
                AEStronglyMeasurable Dg (volume.restrict W) ∧
                (∀ y ∈ eBall x (1.51 * s), vecEuclideanNorm (Dg y) ≤ Cₕ * N) ∧
                Real.sqrt (integralAverage (eBall x (1.45 * s)) (fun y =>
                  Kᶜ.indicator (fun z => vecNormSq (h.grad z - Dg z)) y +
                  K.indicator (fun z => vecDot (h.grad z)
                    (matVecMul (symmPart (a z)) (h.grad z))) y)) ≤
                  Cₕ * (2 * D.cEff + ω ^ min (1 / 4 : ℝ) (1 / d)) * N) →
          ∀ h : H1Function (eBall x (4 * s)),
            (∀ φ : H10Function (eBall x (4 * s)), ∫ y in eBall x (4 * s),
              vecDot (matVecMul (a y) (h.grad y)) (φ.grad y) = 0) →
            ∃ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
              let W := eBall x (1.55 * s)
              let b := eBall x (6 * s / 5)
              let L := vecIndicator Kᶜ Dg
              let e := (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator Z h.grad)).toReal
              ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
              (∀ y ∈ W, euclideanCoordLaplacian g y = 0) ∧
              (∀ y ∈ W, Dg y = fun i => euclideanCoordDeriv i g y) ∧
              AEStronglyMeasurable L (volume.restrict b) ∧
              (∀ y ∈ b, vecEuclideanNorm (L y) ≤ Cₕ * e) ∧
              Real.sqrt (integralAverage b (fun y => vecNormSq (vecIndicator Z h.grad y - L y))) ≤
                Cᵦ * (D.cEff + η ^ (1 / 4 : ℝ) + ρ⁻¹ ^ (1 / 4 : ℝ) +
                  v ^ (1 / (4 * d) : ℝ)) * e := by
  obtain ⟨Cᵦ, hCᵦ, hcompare⟩ := harmonic_comparison_of_volume hd Cₕ hCₕ
  refine ⟨Cᵦ, hCᵦ, ?_⟩
  intro D α hSep hα
  obtain ⟨N₀, hN₀⟩ := obstacle_dilate_fraction hd hSep hα
  refine ⟨N₀, ?_⟩
  intro S hS n H hH K Z a x s η ρ v hK hZ hs hη hηext hρ hv hsum htail ha hcover hz
    I hI hsmall hsep hharm h hsol
  obtain ⟨ω, hω, hω₁, hnum, hfrac⟩ :=
    hN₀ S hS n H hH x s η ρ v hs hη (hηext.trans (etaExt_le_one hd)) hρ hv hsum htail I hI hsmall hsep
  exact hcompare K Z a x s D.cEff η ρ v ω hK hZ hs D.cEff_pos.le hη
    ((by norm_num : (1 : ℝ) ≤ 4).trans hρ) hv hω hω₁ hnum ha hcover hz h
    (hharm ω hω hω₁ hfrac h hsol)

end IsotropicDrift.Foundations.GradientCore

end
