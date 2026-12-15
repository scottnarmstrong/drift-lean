/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.CurrentSolution
import PDEFoundation.Measure.BallVolume
import PDEFoundation.Sobolev.Mean

/-!
# Smooth-current cell weights: `|a_W| ≤ C S^{1-d}`, `|∇_x a_W| ≤ C S^{-d}` (Section 11)

Adapted from the library `Foundations/NewtonForms/TestPairs.lean` (radial mollifier) to a general
admissible mollifier; `C = C(d, Φ)`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations.NewtonGreen Foundations.NewtonForms

variable {d : ℕ} (Φ : Vec d → ℝ)

open Classical in
/-- The smooth-current cell weight `1_{S_z}(W) ⨍_{3W/2} (V + ∇Ψ)`. -/
@[expose] noncomputable def currentWeight (S : ℝ) (z : Vec d) (Q : Set (Vec d))
    (s : Prop) (i : Fin d) (x : Vec d) : Vec d :=
  fun k => if s then integralAverage Q (fun y => currentField Φ S z i x y k) else 0

variable {Φ}

/-- The smooth-current weights satisfy `|a_W| ≤ C S^{1-d}` and
`|a_W(x') - a_W(x)| ≤ C S^{-d} |x' - x|` for `x, x' ∈ B_{2S}(z)`. -/
theorem exists_currentWeight_bounds (hΦ : MollifierSpec Φ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ (z : Vec d) {Q : Set (Vec d)},
      MeasurableSet Q → ∀ (s : Prop), (s → Q ⊆ euclideanBall z (6 * S)) →
      ∀ i k : Fin d, ∀ x ∈ euclideanClosedBall z (2 * S),
        |currentWeight Φ S z Q s i x k| ≤ C * S ^ (1 - (d : ℝ)) ∧
        ∀ x' ∈ euclideanClosedBall z (2 * S),
          |currentWeight Φ S z Q s i x' k - currentWeight Φ S z Q s i x k| ≤
            C * S ^ (-(d : ℝ)) * vecEuclideanNorm (x' - x) := by
  obtain ⟨C, hC, h⟩ := exists_currentField_bounds hΦ hd
  refine ⟨C, hC, fun {S} hS z {Q} hQ s hsub i k x hx => ?_⟩
  have hR : 0 < 6 * S := by positivity
  have he : 0 ≤ C * S ^ (1 - (d : ℝ)) := mul_nonneg hC (Real.rpow_nonneg hS.le _)
  have he' : 0 ≤ C * S ^ (-(d : ℝ)) := mul_nonneg hC (Real.rpow_nonneg hS.le _)
  by_cases hs : s
  swap
  · have h0 (w : Vec d) : currentWeight Φ S z Q s i w k = 0 := by
      simp only [currentWeight, hs, ite_false]
    refine ⟨?_, fun x' _ => ?_⟩
    · rw [h0, abs_zero]
      exact he
    · rw [h0, h0, sub_zero, abs_zero]
      exact mul_nonneg he' (vecEuclideanNorm_nonneg _)
  have hQB := hsub hs
  have hfin : volume Q ≠ ⊤ :=
    ((measure_mono hQB).trans_lt (volume_euclideanBall_ne_top z hR.le).lt_top).ne
  have hclosed : ∀ y ∈ Q, y ∈ euclideanClosedBall z (6 * S) := by
    intro y hy
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp (hQB hy)).le
  have hrep (w : Vec d) : currentWeight Φ S z Q s i w k =
      integralAverage Q (fun y => currentField Φ S z i w y k) := by
    simp only [currentWeight, hs, ite_true]
  have hint {w : Vec d} (hw : w ∈ euclideanClosedBall z (2 * S)) :
      IntegrableOn (fun y => currentField Φ S z i w y k) Q := by
    have hcont : ContinuousOn (fun y => currentField Φ S z i w y k)
        (euclideanClosedBall z (6 * S)) := by
      intro y hy
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have hb : ∀ᶠ y' in 𝓝[euclideanClosedBall z (6 * S)] y,
          ‖currentField Φ S z i w y' k - currentField Φ S z i w y k‖ ≤
            C * S ^ (1 / 2 - (d : ℝ)) * vecEuclideanNorm (y' - y) ^ (1 / 2 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with y' hy'
        rw [Real.norm_eq_abs]
        exact (h hS z i w hw).2.1 k y hy y' hy'
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
      have hc : Continuous fun y' : Vec d =>
          C * S ^ (1 / 2 - (d : ℝ)) * vecEuclideanNorm (y' - y) ^ (1 / 2 : ℝ) := by
        refine continuous_const.mul (Continuous.rpow_const ?_ fun _ => Or.inr (by norm_num))
        have hn : Continuous fun y' : Vec d => Real.sqrt (vecNormSq (y' - y)) :=
          Real.continuous_sqrt.comp
            (contDiff_vecNormSq.continuous.comp (continuous_id.sub continuous_const))
        exact hn.congr fun y' => by
          rw [← vecEuclideanNorm_sq, Real.sqrt_sq (vecEuclideanNorm_nonneg _)]
      have h0 := (hc.tendsto y).mono_left
        (nhdsWithin_le_nhds (s := euclideanClosedBall z (6 * S)))
      have hz : vecEuclideanNorm (y - y) = 0 := by
        rw [sub_self]
        simp [vecEuclideanNorm, vecNormSq, vecDot]
      rwa [hz, Real.zero_rpow (by norm_num), mul_zero] at h0
    exact (hcont.integrableOn_compact (isCompact_euclideanClosedBall z hR.le)).mono_set
      hclosed
  constructor
  · rw [hrep]
    exact abs_integralAverage_le hfin he fun y hy => (h hS z i x hx).1 k y (hclosed y hy)
  intro x' hx'
  rw [hrep, hrep]
  have hsub' : integralAverage Q (fun y => currentField Φ S z i x' y k) -
        integralAverage Q (fun y => currentField Φ S z i x y k) =
      integralAverage Q (fun y => currentField Φ S z i x' y k -
        currentField Φ S z i x y k) := by
    unfold integralAverage
    rw [integral_sub (hint hx') (hint hx), mul_sub]
  rw [hsub']
  exact abs_integralAverage_le hfin (mul_nonneg he' (vecEuclideanNorm_nonneg _))
    fun y hy => (h hS z i x hx).2.2.2 x' hx' k y (hclosed y hy)


end IsotropicDrift.Construction

end
