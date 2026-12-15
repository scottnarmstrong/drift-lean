/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Cutoff.Ball
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # The cutoff on a processed ball -/

public section

open Set Filter
open scoped Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The smooth cutoff used at Section 8.
The fixed radial formula makes the cutoff compatible with transports.
The inner plateau extends across the child sphere and the topological
support is strictly inside the ball of radius `3*b/2`. -/
theorem canonical_removal_cutoff (p : Vec d) {b : ℝ} (hb : 0 < b) :
    let ζ := canonicalBallCutoff p (9 * b / 8) (3 * b / 2)
    ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ euclideanBall p (3 * b / 2) ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x ∈ euclideanClosedBall p b, ζ x = 1 ∧ classicalGradient ζ x = 0) ∧
      (∀ x, vecEuclideanNorm (classicalGradient ζ x) ≤ 128 / b) := by
  let r := 9 * b / 8
  let R := 3 * b / 2
  intro ζ
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hbR : r < R := by dsimp [r, R]; linarith only [hb]
  refine ⟨canonicalBallCutoff_smooth p hr hbR, canonicalBallCutoff_hasCompactSupport hr hbR,
    canonicalBallCutoff_tsupport_subset_outer hr hbR, fun x =>
      ⟨canonicalBallCutoff_nonneg p r R x, canonicalBallCutoff_le_one p r R x⟩, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ euclideanBall p r := euclideanClosedBall_subset_euclideanBall hb.le
      (show b < r by dsimp [r]; linarith only [hb]) hx
    have hplateau : ζ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_euclideanBall p r).mem_nhds hx'] with y hy
      exact canonicalBallCutoff_eq_one_on_inner hr hbR hy
    refine ⟨hplateau.eq_of_nhds, ?_⟩
    ext i
    rw [classicalGradient_apply, hplateau.fderiv_eq (𝕜 := ℝ)]
    change (fderiv ℝ (Function.const (Vec d) (1 : ℝ)) x) (basisVec i) = _
    rw [fderiv_const]
    rfl
  · intro x
    refine (canonicalBallCutoff_gradient_bound (x₀ := p) hr hbR x).trans ?_
    have hR : R - r = (3 / 8 : ℝ) * b := by dsimp [R, r]; ring
    rw [hR, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ hb.le
    norm_num

end IsotropicDrift.Construction
