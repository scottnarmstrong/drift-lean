/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.Weights
public import IsotropicDrift.Foundations.ContractionClaim.SqrtPerturbation
public import IsotropicDrift.Foundations.PoincareForms.Domains
public import PDEFoundation.Sobolev.Mean
import PDEFoundation.Measure.BallVolume
import PDEFoundation.Sobolev.H1.Pairing

/-! # The normalized exterior energy of the parent

The paper, Section 10 and
Section 8. The squared underlined L² norm is the spatial average
of the squared norm of the exterior gradient.
-/

public section

open MeasureTheory Matrix PDE Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations.ContractionClaim

/-- The exterior energy on the ball of radius ℓ/4 is bounded by a dimensional
multiple of the parent's weighted energy on the cube of side ℓ. -/
theorem exterior_energy_le_parent_energy (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec d) {ℓ : ℝ}, 0 < ℓ →
      ∀ (K : Set (Vec d)), MeasurableSet K →
      ∀ (c : Vec d → Mat d) {μ M κ : ℝ}, EllipticOn (cube w ℓ) c μ M →
      κ ≤ 1 / 2 →
      (∀ᵐ x ∂volume.restrict (cube w ℓ), x ∉ K → MatOpNormLE (c x - 1) κ) →
      ∀ v : H1Function (cube w ℓ),
        integralAverage (euclideanBall w (ℓ / 4))
          (Kᶜ.indicator fun x => vecEuclideanNorm (v.grad x) ^ 2) ≤
        C * integralAverage (cube w ℓ)
          (fun x => vecEuclideanNorm (CFC.sqrt (symmPart (c x)) *ᵥ v.grad x) ^ 2) := by
  let V := (volume (euclideanBall (0 : Vec d) 1)).toReal
  have hV : 0 < V := volume_euclideanBall_toReal_pos _ one_pos
  refine ⟨2 * 4 ^ d / V, by positivity, ?_⟩
  intro w ℓ hℓ K hK c μ M κ hc hκ hclose v
  let W := cube w ℓ
  let B := euclideanBall w (ℓ / 4)
  let Y := fun x => CFC.sqrt (symmPart (c x)) *ᵥ v.grad x
  have hb : 0 < ℓ / 4 := by positivity
  have hBW : B ⊆ W := by
    change B ⊆ cube w ℓ
    rw [PoincareForms.cube_eq_metric_ball w hℓ]
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt (norm_le_vecEuclideanNorm _)
      (((mem_euclideanBall_iff_vecEuclideanNorm_lt hb).mp hx).trans
        (by linarith only [hℓ]))
  have hBvol : (volume B).toReal = (ℓ / 4) ^ d * V :=
    volume_euclideanBall_toReal_eq_unit_mul_of_pos w hb
  have hWvol : (volume W).toReal = ℓ ^ d := by
    rw [PoincareForms.volume_cube w hℓ, ENNReal.toReal_ofReal (pow_nonneg hℓ.le _)]
  have hYi : IntegrableOn (fun x => vecEuclideanNorm (Y x) ^ 2) W := by
    simp only [vecEuclideanNorm_sq]
    exact integrableOn_vecNormSq_of_memVectorL2On
      (memVectorL2On_sqrt_symmPart_mulVec hc v.gradMemL2)
  have hvi : IntegrableOn (Kᶜ.indicator fun x => vecEuclideanNorm (v.grad x) ^ 2) W := by
    simp only [vecEuclideanNorm_sq]
    exact (integrableOn_vecNormSq_of_memVectorL2On v.gradMemL2).indicator hK.compl
  have hle : (Kᶜ.indicator fun x => vecEuclideanNorm (v.grad x) ^ 2) ≤ᵐ[volume.restrict W]
      (fun x => 2 * vecEuclideanNorm (Y x) ^ 2) := by
    filter_upwards [hc.symmPart_posSemidef_ae, hclose] with x hs hclosex
    by_cases hx : x ∈ K
    · rw [indicator_of_notMem (not_not_intro hx)]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
    · rw [indicator_of_mem (show x ∈ Kᶜ from hx)]
      have h := (vecEuclideanNorm_sq_sqrt_symmPart_bounds hκ (hclosex hx) hs (v.grad x)).1
      linarith only [h]
  have hleW := integral_mono_ae hvi (hYi.const_mul 2) hle
  have hleB := setIntegral_mono_set hvi
    (Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => sq_nonneg _) x)
    (Filter.Eventually.of_forall hBW)
  rw [integral_const_mul] at hleW
  change integralAverage B _ ≤ (2 * 4 ^ d / V) * integralAverage W (fun x => vecEuclideanNorm (Y x) ^ 2)
  rw [integralAverage, integralAverage, hBvol, hWvol]
  refine (mul_le_mul_of_nonneg_left (hleB.trans hleW) (inv_nonneg.mpr (by positivity))).trans_eq ?_
  rw [div_pow]
  field_simp

end IsotropicDrift.Foundations.ContractionClaim

end
