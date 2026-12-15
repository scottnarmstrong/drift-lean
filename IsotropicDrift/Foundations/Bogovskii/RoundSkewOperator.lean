/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundDensityScale
public import IsotropicDrift.Foundations.Bogovskii.RoundHomotopyScale
public import IsotropicDrift.Foundations.Bogovskii.RoundHomotopyDivergence
public import IsotropicDrift.Foundations.Bogovskii.ContinuousRoundHomotopy
import IsotropicDrift.Foundations.DeRham.RayKernel

/-!
# Supported round skew operators with uniform bounds

Notably Section 4 of an earlier version,
Section 9 of an earlier version and Section 11 of an earlier version.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The round-ball formula agrees with the ambient de Rham
source-variable formula on the literally zero-extended current. -/
theorem roundHomotopy_eq_skewHomotopy_indicator {d : ℕ}
    (c : Vec d) (R : ℝ) (θ : Vec d → ℝ) (J : Vec d → Vec d) (x : Vec d) :
    roundHomotopy c R θ J x = DeRham.skewHomotopy θ ((euclideanBall c R).indicator J) x := by
  ext i j
  let U := euclideanBall c R
  let f := fun z => roundHomotopyKernel θ x z i * J z j - roundHomotopyKernel θ x z j * J z i
  change (∫ z in U, f z) = ∫ z, DeRham.rayKernel θ x z i * (U.indicator J) z j -
    DeRham.rayKernel θ x z j * (U.indicator J) z i
  rw [← integral_indicator (measurableSet_euclideanBall c R)]
  apply integral_congr_ae
  filter_upwards with z
  have he : DeRham.rayKernel θ x z = roundHomotopyKernel θ x z := rfl
  by_cases hz : z ∈ euclideanBall c R <;> simp [U, hz, he, f]

/-- Strictly interior compact current support gives strictly interior
compact support of the same continuous source-variable potential. -/
theorem roundHomotopy_compactSupport_inside {d : ℕ} {c : Vec d} {R : ℝ}
    {θ : Vec d → ℝ} {J : Vec d → Vec d} (hθc : HasCompactSupport θ)
    (hJc : HasCompactSupport J) (hθs : tsupport θ ⊆ euclideanBall c R)
    (hJs : tsupport J ⊆ euclideanBall c R) :
    HasCompactSupport (roundHomotopy c R θ J) ∧ tsupport (roundHomotopy c R θ J) ⊆ euclideanBall c R := by
  have hJ : (euclideanBall c R).indicator J = J := by
    funext y
    by_cases hy : y ∈ euclideanBall c R
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport (fun h => hy (hJs h))]
  have h : roundHomotopy c R θ J = DeRham.skewHomotopy θ J := by
    funext x
    rw [roundHomotopy_eq_skewHomotopy_indicator, hJ]
  rw [h]
  exact DeRham.tsupport_skewHomotopy_subset_euclideanBall hθc hJc hθs hJs

/-- For a mass-one smooth density on the unit ball, the rescaled
kernel gives the same scale-invariant derivative constant on every
ball. Its continuous representative is supported in the closed ball,
vanishes on the boundary, and recovers any ambient solenoidal input. -/
theorem exists_scaledRoundSkewOperator {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : (d : ℝ) < q)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) (hθ₁ : (∫ x, θ x) = 1) :
    let p := ENNReal.ofReal q
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      let U := euclideanBall c R
      ∀ {J : Vec d → Vec d}, (∀ i : Fin d, MemLp (fun x => J x i) p (volumeOn U)) →
      let P := roundHomotopy c R (scaledRoundDensity c R θ) J
      Continuous P ∧ (∀ x ∉ U, P x = 0) ∧
      (DeRham.is_solenoidal (U.indicator J) → DeRham.has_column_divergence P (U.indicator J)) ∧
      ∃ H : Fin d → Fin d → W1pFunction U p,
        (∀ i j, (H i j).HasSupportedSmoothApproximation) ∧
        (∀ i j, (⇑(H i j) : Vec d → ℝ) =ᵐ[volumeOn U] fun x => P x i j) ∧
        ∀ i j k, eLpNorm (fun x => (H i j).grad x k) p (volumeOn U) ≤
          C * (eLpNorm (fun x => J x i) p (volumeOn U) + eLpNorm (fun x => J x j) p (volumeOn U)) := by
  obtain ⟨C, hC, h⟩ := exists_scaledRoundHomotopy_sobolev hd hq hθ hθc hθs
  refine ⟨C, hC, ?_⟩
  intro c R hR U J hJ P
  obtain ⟨hs, hsc, hss, hsm⟩ := scaledRoundDensity_properties c hR hθ hθc hθs hθ₁
  exact ⟨continuous_roundHomotopy hd hq hR hs hsc hss hJ,
    fun x hx => roundHomotopy_eq_zero_of_notMem_ball hR
      (fun y hy => image_eq_zero_of_notMem_tsupport (fun hyt => hy (hss hyt))) hx,
    has_column_divergence_roundHomotopy hd hq hR hs hsc hss hsm hJ, h c hR hJ⟩

end IsotropicDrift.Foundations.Bogovskii
