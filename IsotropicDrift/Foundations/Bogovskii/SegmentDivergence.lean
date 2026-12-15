/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Inequalities.SmoothSegment

/-!
# Weak divergence of the segment pairing

The mean-zero compatibility in Section 2 of an earlier version and Section 11 of an earlier version.
The pairing averages the oriented segment from each source point to a point
sampled from the density. On a test gradient the segment integral collapses
to the difference of the two endpoint values.
-/

public section

namespace IsotropicDrift.Foundations.Bogovskii

open PDE MeasureTheory
open scoped ContDiff

/-- The averaged segment pairing used to construct the Bogovskiĭ current.
The orientation from the source to the density gives positive divergence
at the source in the distributional convention. -/
@[expose] noncomputable def segmentDivergencePairing {d : ℕ} (U : Set (Vec d))
    (θ F : Vec d → ℝ) (G : Vec d → Vec d) : ℝ :=
  ∫ z in U, F z * ∫ y in U, θ y *
    ∫ t in (0 : ℝ)..1, vecDot (G (segmentBlend y t z)) (y - z)

/-- The segment pairing on a smooth test gradient has the two expected
endpoint contributions. -/
theorem segmentDivergencePairing_classicalGradient {d : ℕ} {U : Set (Vec d)}
    {θ F φ : Vec d → ℝ} (hθ : IntegrableOn θ U) (hF : IntegrableOn F U)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    segmentDivergencePairing U θ F (classicalGradient φ) =
      (∫ z in U, F z) * (∫ y in U, θ y * φ y) -
        (∫ y in U, θ y) * (∫ z in U, F z * φ z) := by
  obtain ⟨C, _, hC⟩ := hφc.exists_bound_iteratedFDeriv hφ 0
  have hbound : ∀ x, ‖φ x‖ ≤ C := by
    intro x
    simpa only [norm_iteratedFDeriv_zero] using hC 0 le_rfl x
  have hφm : AEStronglyMeasurable φ (volume.restrict U) :=
    hφ.continuous.aestronglyMeasurable
  have hθφ := hθ.mul_bdd hφm (Filter.Eventually.of_forall hbound)
  have hFφ := hF.mul_bdd hφm (Filter.Eventually.of_forall hbound)
  have hin (z : Vec d) :
      (∫ y in U, θ y * ∫ t in (0 : ℝ)..1,
        vecDot (classicalGradient φ (segmentBlend y t z)) (y - z)) =
        (∫ y in U, θ y * φ y) - (∫ y in U, θ y) * φ z := by
    simp_rw [← sub_eq_integral_vecDot_classicalGradient_along_segment hφ, mul_sub]
    rw [integral_sub hθφ (hθ.mul_const (φ z)), integral_mul_const]
  unfold segmentDivergencePairing
  simp_rw [hin, mul_sub]
  have hmul (z : Vec d) :
      F z * ((∫ y in U, θ y) * φ z) = (∫ y in U, θ y) * (F z * φ z) := by ring
  simp_rw [hmul]
  rw [integral_sub (hF.mul_const _) (hFφ.const_mul _), integral_mul_const, integral_const_mul]

/-- For mean-zero data and a mass-one density, the segment pairing satisfies
the distributional divergence equation on every compact smooth test. -/
theorem segmentDivergencePairing_classicalGradient_of_mean_zero {d : ℕ}
    {U : Set (Vec d)} {θ F φ : Vec d → ℝ}
    (hθ : IntegrableOn θ U) (hF : IntegrableOn F U)
    (hθone : ∫ y in U, θ y = 1) (hFzero : ∫ z in U, F z = 0)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    segmentDivergencePairing U θ F (classicalGradient φ) = -(∫ z in U, F z * φ z) := by
  rw [segmentDivergencePairing_classicalGradient hθ hF hφ hφc, hθone, hFzero,
    zero_mul, one_mul, zero_sub]

end IsotropicDrift.Foundations.Bogovskii
