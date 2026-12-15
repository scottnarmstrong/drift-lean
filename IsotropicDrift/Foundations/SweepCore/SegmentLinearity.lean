/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.SegmentCurrent
import IsotropicDrift.Foundations.SweepCore.KernelLinearity

/-!
# Linearity of the segment correction

The segment correction in Section 8 depends linearly on the scalar
source when the star center density is fixed.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham Bogovskii

variable {d : ℕ}

private theorem integrable_segmentKernel_mul (hd : 2 ≤ d) {c x : Vec d} {R M : ℝ}
    (hR : 0 < R) (hx : x ∈ euclideanBall c R) {θ f : Vec d → ℝ}
    (hθ : Measurable θ) (hθM : ∀ y, |θ y| ≤ M)
    (hθ₀ : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hf : MemLp f (2 * d : ℕ) (volumeOn (euclideanBall c R)))
    (hf₀ : ∀ y ∉ euclideanBall c R, f y = 0) (i : Fin d) :
    Integrable (fun y => bogovskiiKernel θ x y i * f y) := by
  let U := euclideanBall c R
  let K := fun y => bogovskiiKernel θ x y i
  have hPair : Measurable (fun y : Vec d => (x, y)) := measurable_const.prodMk measurable_id
  have hK : Measurable K := (measurable_bogovskiiKernel_coordinate hθ i).comp hPair
  have hI : IntegrableOn (fun y => K y * f y) U :=
    integrable_sweepKernel_mul hd hR hx hK
      (fun y hy hxy => (abs_apply_le_vecEuclideanNorm (bogovskiiKernel θ x y) i).trans
        (norm_bogovskiiKernel_le_of_bounded hR hθM hθ₀ hx hy hxy)) hf
  have he : U.indicator (fun y => K y * f y) = fun y => K y * f y := by
    funext y
    by_cases hy : y ∈ U
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, hf₀ y hy, mul_zero]
  rw [← he]
  exact hI.integrable_indicator (measurableSet_euclideanBall c R)

/-- For a fixed bounded density supported in the solve ball, the
segment current is linear in the compactly supported scalar datum
at each point in the ball. -/
theorem sweepSegmentCurrent_add_smul (hd : 2 ≤ d) {c x : Vec d} {R M : ℝ}
    (hR : 0 < R) (hx : x ∈ euclideanBall c R) {θ f g : Vec d → ℝ}
    (hθ : Measurable θ) (hθM : ∀ y, |θ y| ≤ M)
    (hθ₀ : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hf : MemLp f (2 * d : ℕ) (volumeOn (euclideanBall c R)))
    (hg : MemLp g (2 * d : ℕ) (volumeOn (euclideanBall c R)))
    (hf₀ : ∀ y ∉ euclideanBall c R, f y = 0)
    (hg₀ : ∀ y ∉ euclideanBall c R, g y = 0) (a : ℝ) :
    bogovskiiCurrent θ (f + a • g) x = bogovskiiCurrent θ f x + a • bogovskiiCurrent θ g x := by
  funext i
  let K := fun y => bogovskiiKernel θ x y i
  have hf' : Integrable (fun y => K y * f y) :=
    integrable_segmentKernel_mul hd hR hx hθ hθM hθ₀ hf hf₀ i
  have hg' : Integrable (fun y => a * (K y * g y)) :=
    (integrable_segmentKernel_mul hd hR hx hθ hθM hθ₀ hg hg₀ i).const_mul a
  change (∫ y, K y * (f y + a * g y)) = (∫ y, K y * f y) + a * ∫ y, K y * g y
  have he (y : Vec d) : K y * (f y + a * g y) = K y * f y + a * (K y * g y) := by ring
  simp_rw [he]
  rw [integral_add hf' hg', integral_const_mul]

end IsotropicDrift.Foundations.SweepCore
