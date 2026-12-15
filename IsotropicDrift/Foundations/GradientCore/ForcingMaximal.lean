/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.GoodLambda.VitaliReduction
import IsotropicDrift.Foundations.GradientCore.ForcingEnergy
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import PDEFoundation.Geometry.EuclideanBall.Interior
import PDEFoundation.Sobolev.H1.Pairing
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # The forcing comparison on the double ball -/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda Truncation

variable {d : ℕ}

private theorem ofReal_round_mean {z : Vec d} {r : ℝ} (hr : 0 < r)
    {f : Vec d → ℝ} (hf : IntegrableOn f (eBall z r))
    (hf₀ : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (integralAverage (eBall z r) f) =
      (volume (eBall z r))⁻¹ * ∫⁻ x in eBall z r, ENNReal.ofReal (f x) := by
  rw [integralAverage, ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (volume_eBall_pos z hr).ne'
      (volume_eBall_ne_top z hr)), ENNReal.ofReal_toReal (volume_eBall_ne_top z hr),
    ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf₀)]

/-- The estimate for the Dirichlet correction in Section 8.
Here `eBall z r` is the paper's `B^♯` (its radius is `16r` there),
and `U` is `2B`. The factor two uses exactly the lower bound
`σ ≥ ½ Id` on the sampling set. -/
theorem dirichlet_correction_ballEnergy_le_maximal (U Z K : Set (Vec d))
    (hZ : MeasurableSet Z) (z : Vec d) {r : ℝ} (hr : 0 < r) (hsub : eBall z r ⊆ U)
    (a : Vec d → Mat d) (F : Vec d → Vec d) {cEff : ℝ}
    (ha : IsNearIdentityOff cEff (eBall z r) K a)
    (hF : VecMemLp 2 (eBall z r) F)
    (hz : ∀ᵐ x ∂volume.restrict (eBall z r), x ∈ Z → ∀ v,
      (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v))
    (w : H10Function (eBall z r))
    (hsol : ∀ φ : H10Function (eBall z r), ∫ x in eBall z r,
      vecDot (matVecMul (a x) (w.grad x) + F x) (φ.grad x) = 0) :
    ballEnergy (vecIndicator Z w.grad) z r ≤ 2 * forcingMaximal U (sourceSize a F) z := by
  let B := eBall z r
  let H := sourceSize a F
  let f := vecIndicator Z w.grad
  have hest := dirichlet_correction_mean_sq_le B Z hZ a F ha hF hz w hsol
  obtain ⟨ham, _, ⟨c, hc, hell⟩, _⟩ := ha
  have hameas : AEMeasurable a (volume.restrict B) := by
    change AEMeasurable (fun x (i j : Fin d) => a x i j) (volume.restrict B)
    exact aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j =>
      ((continuous_id.matrix_elem i j).comp_aestronglyMeasurable ham).aemeasurable
  have hFg : MemVectorL2On B F := hF
  have hFm : AEStronglyMeasurable F (volume.restrict B) :=
    (aemeasurable_pi_iff.2 fun i => (hFg i).aemeasurable).aestronglyMeasurable
  have hH : MemLp H 2 (volume.restrict B) :=
    memLp_fluxMagnitude hc hameas hFm hFg.memLp_vecEuclideanNorm hell
  have hw : MemVectorL2On B w.grad := w.toH1Function.gradMemL2
  have hf : MemVectorL2On B f := by
    intro i
    change MemLp (fun x => f x i) 2 (volumeOn B)
    refine (memLp_congr_ae ?_).mp (MemLp.indicator hZ (hw i))
    apply ae_of_all
    intro x
    change Z.indicator (fun y => w.grad y i) x = vecIndicator Z w.grad x i
    classical
    by_cases hx : x ∈ Z
    · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
    · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]
  have hfi : IntegrableOn (fun x => vecNormSq (f x)) B := by
    simpa only [vecEuclideanNorm_sq, volumeOn, IntegrableOn] using hf.memLp_vecEuclideanNorm.integrable_sq
  have hs : (volume B)⁻¹ * ∫⁻ x in B, ENNReal.ofReal (H x ^ 2) ≤ forcingMaximal U H z := by
    have h := lintegralAverage_le_uncenteredBallMaximal (U.indicator (fun x => H x ^ 2))
      hr (center_mem_euclideanBall z hr)
    rw [← eBall_eq_roundBall z hr] at h
    have he : (∫⁻ x in B, ENNReal.ofReal (H x ^ 2)) =
        ∫⁻ x in B, ENNReal.ofReal |U.indicator (fun y => H y ^ 2) x| := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (isOpen_eBall z r).measurableSet] with x hx
      rw [indicator_of_mem (hsub hx), abs_of_nonneg (sq_nonneg _)]
    rw [he]
    exact h
  unfold ballEnergy
  rw [← ofReal_round_mean hr hfi (fun _ => vecNormSq_nonneg _)]
  calc
    _ ≤ ENNReal.ofReal (2 * integralAverage B (fun x => H x ^ 2)) :=
      ENNReal.ofReal_le_ofReal hest
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ofReal_round_mean hr hH.integrable_sq (fun _ => sq_nonneg _)]
      exact mul_le_mul_right hs _

end IsotropicDrift.Foundations.GradientCore

end
