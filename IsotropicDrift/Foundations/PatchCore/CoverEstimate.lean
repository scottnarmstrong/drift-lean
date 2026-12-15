/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.BallScaling
import IsotropicDrift.Foundations.PatchCore.CoverNorm
import IsotropicDrift.Foundations.PatchCore.GradientCover
import IsotropicDrift.Proofs.Holes.ComponentTopology
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Patch-ball estimate from normalized interior estimates

The aggregation in Section 11 uses finitely many balls at a
fixed fraction of the patch radius. The (L^2) term carries the
factor (R^{-(d-1)/2}) needed to cancel the volume factor in the energy estimate.
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

/-- Aggregate the normalized estimates of Section 11 on the cover
of the patch ball. The constants are fixed by the dimension. -/
theorem patch_denormalize_cover (d : ℕ) (hd : 3 ≤ d) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ (f g h : Vec d → ℝ) (T : ℝ≥0∞),
      let B := eBall c (1.8 * R)
      let U := eBall c (1.65 * R)
      let r := 0.03 * R
      AEStronglyMeasurable g (volume.restrict B) →
      (∀ y : Vec d, eBall y (2 * r) ⊆ B →
        avgLpNorm (2 * d : ℕ) (eBall y r) g ≤
          T * (avgLpNorm 2 (eBall y (2 * r)) f +
            avgLpNorm (2 * d : ℕ) (eBall y (2 * r)) h)) →
      eLpNorm g (2 * d : ℕ) (volume.restrict U) ≤ (N : ℝ≥0∞) * T *
        (ENNReal.ofReal (C * R ^ (-((d : ℝ) - 1) / 2)) *
            eLpNorm f 2 (volume.restrict B) +
          eLpNorm h (2 * d : ℕ) (volume.restrict B)) := by
  obtain ⟨N, hN⟩ := patch_gradient_cover d
  obtain ⟨A, hA, hDen⟩ := patch_ball_denormalize hd
  let e : ℝ := -((d : ℝ) - 1) / 2
  let C := A * (0.03 : ℝ) ^ e
  have hC : 0 < C := mul_pos hA (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨N, C, hC, ?_⟩
  intro c R hR f g h T B U r hgm hnorm
  have hr : 0 < r := mul_pos (by norm_num) hR
  obtain ⟨z, hcov, hDouble⟩ := hN c R hR
  have hU : U ⊆ B := eBall_mono_radius _ (by linarith only [hR])
  let V (j : Fin N) := eBall (z j) r
  have hSub (j : Fin N) : V j ⊆ B :=
    (eBall_mono_radius _ (by change r ≤ 2 * r; linarith only [hr])).trans (hDouble j)
  have hCover : U ⊆ ⋃ j, V j := by
    intro x hx
    apply hcov
    change vecEuclideanNorm (x - c) ≤ 1.65 * R
    exact (show vecEuclideanNorm (x - c) < _ from hx).le
  have hq : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) :=
    Nat.one_le_cast.mpr (by omega)
  refine (patch_eLpNorm_le_sum_of_cover hq (eBall_isOpen _ _).measurableSet
    (fun _ => (eBall_isOpen _ _).measurableSet) hCover
    (hgm.mono_measure (Measure.restrict_mono_set _ hU))
    (fun j => hgm.mono_measure (Measure.restrict_mono_set _ (hSub j)))).trans ?_
  have hScale : A * r ^ e = C * R ^ e := by
    rw [show r = 0.03 * R from rfl, Real.mul_rpow (by norm_num) hR.le, ← mul_assoc]
  have hLocal (j : Fin N) :
      eLpNorm g (2 * d : ℕ) (volume.restrict (V j)) ≤ T *
        (ENNReal.ofReal (C * R ^ e) * eLpNorm f 2 (volume.restrict B) +
          eLpNorm h (2 * d : ℕ) (volume.restrict B)) := by
    have hj := hDen (z j) r hr T f g h (hnorm (z j) (hDouble j))
    change _ ≤ T * (ENNReal.ofReal (A * r ^ e) * _ + _) at hj
    rw [hScale] at hj
    have hμ : volume.restrict (eBall (z j) (2 * r)) ≤ volume.restrict B :=
      Measure.restrict_mono_set _ (hDouble j)
    exact hj.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (eLpNorm_mono_measure _ hμ) bot_le)
        (eLpNorm_mono_measure _ hμ)) bot_le)
  refine (Finset.sum_le_sum (fun j _ => hLocal j)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_assoc _ _ _).symm

end IsotropicDrift.Foundations.PatchCore
