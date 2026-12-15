/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineCurrentL2
public import IsotropicDrift.Foundations.Bogovskii.AveragingDensity

/-!
# Smooth-data Bogovskiĭ right inverse in (L^2)

Section 2 of an earlier version. Compact smooth mean-zero data produce a
compact smooth current with positive ambient weak divergence and a
uniform coordinate derivative bound. The solve set may be a ball or
a star-shaped sector of the annulus.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- For smooth compactly supported data on a bounded domain that is
star-shaped about a nonempty open region, the Bogovskiĭ current has
compact support in the domain and has uniformly bounded (L^2) derivatives. -/
theorem exists_affineCurrent_smooth_L2 {d : ℕ} {U B : Set (Vec d)}
    (hU : MeasurableSet U) (hUfin : volume U ≠ ⊤)
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x ∈ U, ∀ i, |x i| ≤ M)
    (hB : IsOpen B) (hBne : B.Nonempty)
    (hsegment : ∀ y ∈ B, ∀ z ∈ U, segment ℝ y z ⊆ U) :
    ∃ (θ : Vec d → ℝ) (C : ℝ≥0∞), ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ B ∧ (∫ x, θ x) = 1 ∧ C ≠ ⊤ ∧
      ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → tsupport f ⊆ U →
        (∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => affineCurrent f θ x i) ∧
          HasCompactSupport (fun x => affineCurrent f θ x i) ∧
          tsupport (fun x => affineCurrent f θ x i) ⊆ U ∧
          ∀ j : Fin d,
            eLpNorm (fun x => classicalGradient (fun y => affineCurrent f θ y i) x j) 2 volume ≤
              C * eLpNorm f 2 (volume.restrict U)) ∧
        ((∫ x, f x) = 0 → ∀ {φ : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ →
          (∫ x, vecDot (affineCurrent f θ x) (classicalGradient φ x)) = -(∫ x, f x * φ x)) := by
  obtain ⟨θ, hθ, hθc, hθs, _, hθone⟩ := exists_contDiff_integral_eq_one_tsupport_subset hB hBne
  have hex (ij : Fin d × Fin d) :=
    eLpNorm_classicalGradient_affineCurrent_apply_le_of_tsupport hU hUfin hM hUM hθ hθc ij.1 ij.2
  choose A hA hbound using hex
  refine ⟨θ, ∑ ij, A ij, hθ, hθc, hθs, hθone, ENNReal.sum_ne_top.mpr (fun ij _ => hA ij), ?_⟩
  intro f hf hfc hfs
  constructor
  · intro i
    obtain ⟨hwc, hws⟩ := hasCompactSupport_affineCurrent_apply_of_segments hfc hθc
      (fun y hy z hz => hsegment y (hθs hy) z (hfs hz)) i
    refine ⟨contDiff_affineCurrent_apply hf hfc hθ hθc i, hwc, hws, fun j => ?_⟩
    apply (hbound (i, j) hf hfc hfs).trans
    exact mul_le_mul_left (Finset.single_le_sum (f := A) (fun _ _ => zero_le) (Finset.mem_univ (i, j))) _
  · intro hfzero φ hφ hφc
    have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
    have hθi : Integrable θ volume := hθ.continuous.integrable_of_hasCompactSupport hθc
    apply integral_vecDot_affineCurrent_classicalGradient_of_mean_zero hf.continuous.measurable
      hfi hθ.continuous.measurable hθi _ _ hfzero hθone hφ hφc
    · intro i
      exact (hf.continuous.mul (continuous_apply i)).integrable_of_hasCompactSupport hfc.mul_right
    · intro i
      exact (hθ.continuous.mul (continuous_apply i)).integrable_of_hasCompactSupport hθc.mul_right

end IsotropicDrift.Foundations.Bogovskii
