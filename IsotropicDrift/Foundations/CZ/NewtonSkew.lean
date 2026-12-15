/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.NewtonLp
import PDEFoundation.Sobolev.WeakDerivative.Algebra

/-! # The truncated skew convolution on a padded ball

Section 8 of an earlier version and Section 12 of an earlier version.
The two terms of a skew entry have a common scale-independent gradient
bound in the Euclidean norm of the current.
-/

public section

open MeasureTheory Set
open scoped ENNReal Convolution

namespace IsotropicDrift.Foundations.CZ

open PDE NewtonGreen

/-- Each skew entry of the truncated Newton convolution is in W¹ᵖ on
the working ball, with a gradient bound in terms of the Euclidean Lᵖ norm
of the current on the ball padded by the kernel radius. -/
theorem exists_truncated_newton_skew_entry_gradient_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {S R p : ℝ}, 0 < S → 0 < R → 2 ≤ p →
      ∀ (z : Vec d) (i j : Fin d) {F : Vec d → Vec d},
        (∀ k : Fin d, AEStronglyMeasurable (fun x => F x k) (volumeOn (euclideanBall z (R + S)))) →
        MemLp (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p) (volumeOn (euclideanBall z (R + S))) →
        let V := euclideanBall z R
        let K := fun k => euclideanCoordDeriv k (truncatedFundamental (radialMollifier S))
        let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
        let H := (K j ⋆[L, volume] fun x => F x i) - (K i ⋆[L, volume] fun x => F x j)
        MemW1p V (ENNReal.ofReal p) H ∧
          ∃ G : Vec d → Vec d, HasWeakGradientOn V H G ∧ GradMemLpOn V (ENNReal.ofReal p) G ∧
            eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal p) (volumeOn V) ≤
              ENNReal.ofReal (C * p) *
                eLpNorm (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p)
                  (volumeOn (euclideanBall z (R + S))) := by
  obtain ⟨C, hC, hb⟩ := exists_eLpNorm_truncated_newton_second_derivative_on_ball_le d hd
  refine ⟨2 * C, by linarith, fun {S R p} hS hR hp z i j {F} hFm hF => ?_⟩
  let U := euclideanBall z (R + S)
  let V := euclideanBall z R
  let q := ENNReal.ofReal p
  let f (k : Fin d) := fun x : Vec d => F x k
  let K (k : Fin d) := euclideanCoordDeriv k (truncatedFundamental (radialMollifier S))
  let H (k l : Fin d) := K k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f l
  have hp₁ : 1 ≤ q := by
    dsimp only [q]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hf k : eLpNorm (f k) q (volumeOn U) ≤
      eLpNorm (fun x => vecEuclideanNorm (F x)) q (volumeOn U) :=
    eLpNorm_mono_real (hFm k) fun x => by
      rw [Real.norm_eq_abs]
      exact abs_apply_le_vecEuclideanNorm (F x) k
  obtain ⟨h₁, G₁, hg₁, hm₁, hn₁⟩ := hb hS hR hp z j ((hf i).trans_lt hF.eLpNorm_lt_top)
  obtain ⟨h₂, G₂, hg₂, hm₂, hn₂⟩ := hb hS hR hp z i ((hf j).trans_lt hF.eLpNorm_lt_top)
  have hM : MemLp (H j i - H i j) q (volumeOn V) := h₁.sub h₂
  have hm : GradMemLpOn V q (G₁ - G₂) := fun k => (hm₁ k).sub (hm₂ k)
  have hw : HasWeakGradientOn V (H j i - H i j) (G₁ - G₂) :=
    hg₁.sub hg₂ (h₁.locallyIntegrable hp₁) (h₂.locallyIntegrable hp₁)
      (fun k => (hm₁ k).locallyIntegrable hp₁) (fun k => (hm₂ k).locallyIntegrable hp₁)
  refine ⟨⟨⟨_, _, hM, hm, hw⟩, rfl⟩, G₁ - G₂, hw, hm, ?_⟩
  have hnorm {G : Vec d → Vec d} (h : GradMemLpOn V q G) :=
    eLpNorm_toHilbertVecField_eq (volumeOn V) q G
      (aemeasurable_pi_iff.mpr fun k => (h k).aemeasurable).aestronglyMeasurable
  rw [← hnorm hm]
  change eLpNorm (toHilbertVecField (fun x => G₁ x - G₂ x)) q (volumeOn V) ≤ _
  rw [← toHilbertVecField_sub G₁ G₂]
  refine (eLpNorm_sub_le hp₁).trans ?_
  rw [hnorm hm₁, hnorm hm₂]
  refine (add_le_add (hn₁.trans (mul_le_mul_right (hf i) _))
    (hn₂.trans (mul_le_mul_right (hf j) _))).trans_eq ?_
  rw [← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_assoc]

end IsotropicDrift.Foundations.CZ
