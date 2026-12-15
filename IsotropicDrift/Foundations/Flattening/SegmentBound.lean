/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.Maximal
public import IsotropicDrift.Foundations.Bogovskii.SegmentPotentialConvergence
import IsotropicDrift.Foundations.Potentials.Hedberg

/-!
# The ballwise segment estimate

The local segment primitive of Section 8 is
bounded by the radius times the centered maximal function.
-/

public section

open MeasureTheory Set PDE PDE.Trudinger
open scoped ENNReal

namespace IsotropicDrift.Foundations.Flattening

open Bogovskii Potentials

private theorem segment_coefficient_eq {d : ℕ} (hd : 0 < d) (c : Vec d)
    {r : ℝ} (hr : 0 < r) :
    (volume (euclideanBall c r)).toReal⁻¹ * ((2 * r) ^ d / (d : ℝ)) =
      (volume (euclideanBall (0 : Vec d) 1)).toReal⁻¹ * ((2 : ℝ) ^ d / (d : ℝ)) := by
  rw [volume_euclideanBall_toReal_eq_unit_mul_of_pos c hr, mul_pow]
  have hvol := volume_euclideanBall_toReal_pos (0 : Vec d) one_pos
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp [hr.ne', hvol.ne', hd']

/-- The averaged segment operator is bounded at each point of the sampling ball
by its radius times a centered maximal function of the input magnitude. -/
theorem exists_segmentPotential_ball_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) {r : ℝ}, 0 < r →
      ∀ {Y : Vec d → Vec d}, AEMeasurable Y (volumeOn (euclideanBall c r)) →
        ∀ x ∈ euclideanBall c r,
          ‖segmentPotential (euclideanBall c r) (euclideanBall c r) Y x‖ₑ ≤
            ENNReal.ofReal (C * r) *
              centeredBallMaximal ((euclideanBall c r).indicator fun y => vecEuclideanNorm (Y y)) x := by
  obtain ⟨K, hK, hnear⟩ := exists_lintegral_ball_rieszKernelOne_mul_enorm_le d hd
  let a := (volume (euclideanBall (0 : Vec d) 1)).toReal⁻¹ * ((2 : ℝ) ^ d / (d : ℝ))
  have ha : 0 < a := by
    dsimp only [a]
    exact mul_pos (inv_pos.mpr (volume_euclideanBall_toReal_pos _ one_pos))
      (div_pos (by positivity) (by exact_mod_cast (show 0 < d by omega)))
  refine ⟨a * K * 2 ^ d * 2, by positivity, ?_⟩
  intro c r hr Y hY x hx
  let L := euclideanBall c r
  let g := L.indicator fun y => vecEuclideanNorm (Y y)
  have hL : MeasurableSet L := measurableSet_euclideanBall c r
  have hg : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff hL).mpr
      (measurable_vecEuclideanNorm.comp_aemeasurable hY).aestronglyMeasurable
  have hsub : L ⊆ euclideanBall x (2 * r) := by
    intro y hy
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr] at hx hy
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * r)]
    have he : y - x = (y - c) + -(x - c) := by abel
    rw [he]
    exact (vecEuclideanNorm_add_le _ _).trans_lt
      (by rw [vecEuclideanNorm_neg, two_mul]; exact add_lt_add hy hx)
  have hD := enorm_segmentPotential_le_riesz_of_aemeasurable (by omega) hL hL
    (by positivity : 0 < 2 * r)
    (fun _ hy => hasEuclideanDiameterLE_euclideanBall c hr hx hy) hY
  rw [segment_coefficient_eq (by omega) c hr] at hD
  have hkernel : lintegralRieszOn L (fun y => ENNReal.ofReal (vecEuclideanNorm (Y y))) x ≤
      ∫⁻ y in euclideanBall x (2 * r), ENNReal.ofReal (rieszKernelOne d (x - y)) * ‖g y‖ₑ := by
    refine le_trans ?_ (lintegral_mono_set hsub)
    unfold lintegralRieszOn
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hL] with y hy
    rw [show g y = vecEuclideanNorm (Y y) from indicator_of_mem hy _,
      Real.enorm_eq_ofReal (vecEuclideanNorm_nonneg (Y y))]
    rfl
  refine hD.trans ((mul_le_mul_right (hkernel.trans (hnear hg x (2 * r) (by positivity))) _).trans ?_)
  refine (mul_le_mul_right (mul_le_mul_left
    (mul_le_mul_right (uncenteredBallMaximal_le_centered g x) _) _) _).trans_eq ?_
  change ENNReal.ofReal a *
    (ENNReal.ofReal K * ((2 : ℝ≥0∞) ^ d * centeredBallMaximal g x) *
      ENNReal.ofReal (2 * r)) =
    ENNReal.ofReal (a * K * 2 ^ d * 2 * r) * centeredBallMaximal g x
  rw [ENNReal.ofReal_mul (show 0 ≤ a * K * 2 ^ d * 2 by positivity),
    ENNReal.ofReal_mul (show 0 ≤ a * K * 2 ^ d by positivity),
    ENNReal.ofReal_mul (mul_nonneg ha.le hK.le), ENNReal.ofReal_mul ha.le,
    ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]
  ac_rfl

end IsotropicDrift.Foundations.Flattening
