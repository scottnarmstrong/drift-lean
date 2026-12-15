/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Round
import IsotropicDrift.Foundations.Extension.BoundaryGeometry
import PDEFoundation.Sobolev.H1.GraphPairing
import PDEFoundation.PDE.DirichletGradientConvergence
import Mathlib.MeasureTheory.Function.Holder

/-! # Sobolev testing for round-domain Neumann identities -/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Clearing

open PDE Neumann

variable {d : ℕ} {U : Set (Vec d)}

/-- Ambient smooth density on a ball, as used by the weak Neumann projection
in Section 8. -/
theorem exists_ball_smooth_gradient_approx (z : Vec (d + 1)) {R : ℝ} (hR : 0 < R)
    {p : ℝ} (hp : 1 ≤ p) (v : W1pFunction (euclideanBall z R) (ENNReal.ofReal p))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : Vec (d + 1) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      euclideanFieldELpNormOn (euclideanBall z R) (ENNReal.ofReal p)
        (classicalGradient φ - v.grad) < ε := by
  let f : Unit → Vec (d + 1) → ℝ := fun _ x => R ^ 2 - euclideanSqDist x z
  have he : euclideanBall z R = ⋃ _ : Unit, {x | ∀ i ∈ (Finset.univ : Finset Unit), 0 < f i x} := by
    ext x
    simp [euclideanBall, f, sub_pos]
  have hin : Extension.HasLocalInwardDirections (euclideanBall z R) := by
    rw [he]
    apply Extension.hasLocalInwardDirections_iUnion_constraints f (fun _ => Finset.univ)
      (fun _ => contDiff_const.sub ((contDiff_euclideanSqDist_left z).of_le (by simp)))
    intro x _
    refine ⟨-(x - z), fun i hi => ?_⟩
    change R ^ 2 - euclideanSqDist x z = 0 at hi
    change 0 < fderiv ℝ (fun y => R ^ 2 - euclideanSqDist y z) x (-(x - z))
    rw [fderiv_const_sub, neg_apply, Extension.fderiv_euclideanSqDist_apply]
    rw [show vecDot (x - z) (-(x - z)) = -vecDot (x - z) (x - z) by
      simp only [vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]]
    change 0 < -(2 * -euclideanSqDist x z)
    rw [show euclideanSqDist x z = R ^ 2 by linarith only [hi]]
    nlinarith only [sq_pos_of_pos hR]
  obtain ⟨φ, hφ, hc, h⟩ := Extension.exists_compact_smooth_approx_of_local_inward_directions
    (isOpen_euclideanBall z R) (Metric.isBounded_ball.subset (euclideanBall_subset_supBall hR))
    hin hp v hε
  refine ⟨φ, hφ, hc, ?_⟩
  change eLpNorm (fun x => vecEuclideanNorm ((classicalGradient φ - v.grad) x))
    (ENNReal.ofReal p) (volumeOn _) < ε
  exact (le_add_of_nonneg_left bot_le).trans_lt h

/-- The Neumann identity extends from energy tests to the conjugate Sobolev
space when smooth gradients are dense (Section 8). -/
theorem neumann_test_of_smooth_gradient_approx (hU : IsOpen U)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hApprox : ∀ (v : W1pFunction U (ENNReal.ofReal q)) {ε : ℝ≥0∞}, 0 < ε →
      ∃ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
        euclideanFieldELpNormOn U (ENNReal.ofReal q) (classicalGradient φ - v.grad) < ε)
    {Y : Vec d → Vec d} {u : H1Function U} (hu : IsWeakSolution u 0 Y)
    (hG : GradMemLpOn U (ENNReal.ofReal p) u.grad)
    (hY : GradMemLpOn U (ENNReal.ofReal p) Y)
    (v : W1pFunction U (ENNReal.ofReal q)) :
    (∫ x in U, vecDot (u.grad x) (v.grad x)) = ∫ x in U, vecDot (Y x) (v.grad x) := by
  let P := ENNReal.ofReal p
  let Q := ENNReal.ofReal q
  let _ : Fact (1 ≤ P) := ⟨ENNReal.one_le_ofReal.mpr hpq.lt.le⟩
  let _ : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  let _ := hpq.ennrealOfReal
  let B := (innerSL ℝ : HilbertVec d →L[ℝ] HilbertVec d →L[ℝ] ℝ).lpPairing (volumeOn U) P Q
  have hPair {F Z : Vec d → Vec d} (hF : GradMemLpOn U P F) (hZ : GradMemLpOn U Q Z) :
      B hF.toHilbertVectorLp hZ.toHilbertVectorLp = ∫ x in U, vecDot (F x) (Z x) := by
    change (innerSL ℝ : HilbertVec d →L[ℝ] HilbertVec d →L[ℝ] ℝ).lpPairing (volumeOn U) P Q
      hF.toHilbertVectorLp hZ.toHilbertVectorLp = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toHilbertVectorLp, hZ.coeFn_toHilbertVectorLp] with x hx hy
    rw [hx, hy, innerSL_apply_apply]
    exact inner_toHilbertVec_eq_vecDot _ _
  let W : Set (HilbertVectorLp U Q) :=
    {a | B hG.toHilbertVectorLp a = B hY.toHilbertVectorLp a}
  have hClosed : IsClosed W := isClosed_eq (B hG.toHilbertVectorLp).continuous
    (B hY.toHilbertVectorLp).continuous
  have hv : v.gradMemLp.toHilbertVectorLp ∈ closure W := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨φ, hφ, hc, ha⟩ := hApprox v (ENNReal.ofReal_pos.mpr hε)
    let w := W1pFunction.ofContDiff hU (hφ.of_le (by norm_num)) hc Q
    let w₂ := (W1pFunction.ofContDiff hU (hφ.of_le (by norm_num)) hc 2).toH1Function
    have hEq : B hG.toHilbertVectorLp w.gradMemLp.toHilbertVectorLp =
        B hY.toHilbertVectorLp w.gradMemLp.toHilbertVectorLp := by
      rw [hPair hG w.gradMemLp, hPair hY w.gradMemLp]
      change (∫ x in U, vecDot (u.grad x) (w₂.grad x)) = ∫ x in U, vecDot (Y x) (w₂.grad x)
      simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_add] using hu.2.2 w₂
    refine ⟨w.gradMemLp.toHilbertVectorLp, hEq, ?_⟩
    rw [dist_comm, dist_eq_norm]
    let hD : GradMemLpOn U Q (w.grad - v.grad) :=
      fun i => (w.gradMemLp i).sub (v.gradMemLp i)
    have he : w.gradMemLp.toHilbertVectorLp - v.gradMemLp.toHilbertVectorLp =
        hD.toHilbertVectorLp := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub w.gradMemLp.toHilbertVectorLp v.gradMemLp.toHilbertVectorLp,
        w.gradMemLp.coeFn_toHilbertVectorLp, v.gradMemLp.coeFn_toHilbertVectorLp,
        hD.coeFn_toHilbertVectorLp] with x h₁ h₂ h₃ h₄
      rw [h₁, Pi.sub_apply, h₂, h₃, h₄]
      ext i
      rfl
    rw [he, GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm]
    exact (ENNReal.toReal_lt_toReal (ne_top_of_lt (ha.trans_le le_top)) ENNReal.ofReal_ne_top).mpr ha |>.trans_eq
      (ENNReal.toReal_ofReal hε.le)
  rw [hClosed.closure_eq] at hv
  change B hG.toHilbertVectorLp v.gradMemLp.toHilbertVectorLp =
    B hY.toHilbertVectorLp v.gradMemLp.toHilbertVectorLp at hv
  rwa [hPair hG v.gradMemLp, hPair hY v.gradMemLp] at hv

end IsotropicDrift.Foundations.Clearing
