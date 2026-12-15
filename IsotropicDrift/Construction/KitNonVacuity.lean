/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitBumps
import PDEFoundation.Analysis.HilbertDictionary
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Existence of an admissible fixed mollifier (Section 11)
-/

public section

open MeasureTheory
open scoped ContDiff

namespace IsotropicDrift.Construction

/-- A smooth radial mollifier with integral one and support strictly inside the unit ball
exists in every dimension (Section 11). -/
theorem exists_mollifier (d : ℕ) : ∃ Φ : PDE.Vec d → ℝ, MollifierSpec Φ := by
  let e : PDE.Vec d ≃L[ℝ] PDE.HilbertVec d := PDE.Internal.toHilbert
  let b : PDE.Vec d → ℝ := fun x => Real.smoothTransition (1 - 4 * ‖e x‖ ^ 2)
  have hb : ContDiff ℝ (⊤ : ℕ∞) b :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul ((contDiff_norm_sq (𝕜 := ℝ)).comp e.contDiff)))
  have hsupport : Function.support b ⊆ e ⁻¹' Metric.closedBall 0 (1 / 2) := by
    intro x hx
    have hx' : 0 < 1 - 4 * ‖e x‖ ^ 2 := by
      change Real.smoothTransition (1 - 4 * ‖e x‖ ^ 2) ≠ 0 at hx
      exact lt_of_not_ge fun h => hx (Real.smoothTransition.zero_of_nonpos h)
    change e x ∈ Metric.closedBall 0 (1 / 2)
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    have hsq := mul_self_le_mul_self (by norm_num : 0 ≤ (1 / 2 : ℝ)) h.le
    rw [← sq, ← sq] at hsq
    linarith only [hsq, hx']
  have hclosed : IsClosed (e ⁻¹' Metric.closedBall 0 (1 / 2)) :=
    Metric.isClosed_closedBall.preimage e.continuous
  have hcompact : IsCompact (e ⁻¹' Metric.closedBall 0 (1 / 2)) :=
    e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hbc : HasCompactSupport b :=
    hcompact.of_isClosed_subset isClosed_closure (closure_minimal hsupport hclosed)
  have hb₀ : b 0 ≠ 0 := by
    simp [b]
  have hI : 0 < ∫ x, b x := by
    apply (integral_pos_iff_support_of_nonneg (fun x => Real.smoothTransition.nonneg _)
      (hb.continuous.integrable_of_hasCompactSupport hbc)).mpr
    exact (isOpen_ne_fun hb.continuous continuous_const).measure_pos volume ⟨0, hb₀⟩
  refine ⟨fun x => b x / ∫ y, b y, hb.div_const _, ?_, ?_, ?_⟩
  · intro x y hxy
    have hnorm : ‖e x‖ = ‖e y‖ := by
      simpa only [e, PDE.Internal.toHilbert_apply, ← PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec] using hxy
    simp only [b, hnorm]
  · rw [integral_div, div_self hI.ne']
  · intro x hx
    have hsub : Function.support (fun y => b y / ∫ z, b z) ⊆ Function.support b :=
      by
        intro y hy hz
        apply hy
        change b y / (∫ z, b z) = 0
        rw [hz, zero_div]
    have hx' := closure_minimal (hsub.trans hsupport) hclosed hx
    change e x ∈ Metric.closedBall 0 (1 / 2) at hx'
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    change PDE.vecEuclideanNorm (x - 0) < 1
    rw [sub_zero, PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
    exact hx'.trans_lt (by norm_num)

end IsotropicDrift.Construction
