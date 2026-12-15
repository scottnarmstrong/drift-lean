/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineAverage
public import IsotropicDrift.Foundations.DeRham.RayKernel

/-!
# Segment support of affine averages

For the round ball and the star-shaped sectors of a round annulus.
The affine density uses the same compact segment region as the supported
de Rham operator.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.Bogovskii

open PDE IsotropicDrift.Foundations.DeRham

/-- A time average of two densities is supported on the union of
segments joining their topological supports. -/
theorem tsupport_affineAverage_subset_segmentRegion {d : ℕ} {f θ : Vec d → ℝ}
    (hf : HasCompactSupport f) (hθ : HasCompactSupport θ) {T : Set ℝ}
    (hs : T ⊆ Ioc 0 1) (a : ℝ → ℝ) :
    tsupport (affineAverage T a f θ) ⊆ segmentRegion (tsupport θ) (tsupport f) := by
  apply closure_minimal _ (isCompact_segmentRegion hθ hf).isClosed
  intro x hx
  by_contra h
  apply hx
  unfold affineAverage
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hst
  have ht₀ : 0 < s := (hs hst).1
  have ht₁ : s ≤ 1 := (hs hst).2
  suffices he : (∫ z, affineDensity f θ s x z) = 0 by rw [he, mul_zero]
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ tsupport f
  · let y := z + s⁻¹ • (x - z)
    have hy : y ∉ tsupport θ := by
      intro hy
      refine h ⟨y, hy, z, hz, s, 1 - s, ht₀.le, sub_nonneg.mpr ht₁, by ring, ?_⟩
      dsimp only [y]
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht₀.ne', one_smul, add_right_comm,
        ← add_smul, add_sub_cancel, one_smul, add_sub_cancel]
    have he : θ y = 0 := image_eq_zero_of_notMem_tsupport hy
    change (s ^ d)⁻¹ * (f z * θ y) = 0
    rw [he, mul_zero, mul_zero]
  · have hz0 : f z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp only [affineDensity, hz0, zero_mul, mul_zero, Pi.zero_apply]

/-- Compact endpoint supports and a star-shaped segment condition
give compact support inside the prescribed solve domain. -/
theorem hasCompactSupport_affineAverage_of_segments {d : ℕ} {U : Set (Vec d)}
    {f θ : Vec d → ℝ} (hf : HasCompactSupport f) (hθ : HasCompactSupport θ)
    (hseg : ∀ y ∈ tsupport θ, ∀ z ∈ tsupport f, segment ℝ y z ⊆ U)
    {T : Set ℝ} (hs : T ⊆ Ioc 0 1) (a : ℝ → ℝ) :
    HasCompactSupport (affineAverage T a f θ) ∧ tsupport (affineAverage T a f θ) ⊆ U := by
  have hsubset := tsupport_affineAverage_subset_segmentRegion hf hθ hs a
  refine ⟨(isCompact_segmentRegion hθ hf).of_isClosed_subset isClosed_closure hsubset, ?_⟩
  intro x hx
  obtain ⟨y, hy, z, hz, hxyz⟩ := hsubset hx
  exact hseg y hy z hz hxyz

end IsotropicDrift.Foundations.Bogovskii
