/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.FacesCore.Cover
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Measure.BallVolume

/-!
# Applying a ball gradient estimate on the doubled cube

The summation over the covering balls in Section 8.
Both input norms and the resulting cube norm use normalized volume.
-/

public section

open Filter MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.FacesCore

variable {d : ℕ}

/-- Combining the ball estimates introduces two finite dimensional factors.
The doubled balls use the energy on `3Q`, and the forcing is bounded on `3Q`. -/
theorem exists_faces_gradient_cover_bound (d : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ C K : ℝ≥0∞, C ≠ ∞ ∧ K ≠ ∞ ∧
      ∀ (y : Vec d) (h : ℝ), 0 < h → ∀ (f g H : Vec d → ℝ) (Cgrad : ℝ≥0∞) {B : ℝ},
        0 ≤ B → (∀ x, 0 ≤ f x) →
        AEStronglyMeasurable f (volumeOn (cube y (3 * h))) →
        AEStronglyMeasurable H (volumeOn (cube y (3 * h))) →
        (∀ᵐ x ∂volumeOn (cube y (3 * h)), |H x| ≤ B) →
        (∀ z, euclideanBall z (h / 8) ⊆ cube y (3 * h) →
          eLpMeanNormOn (euclideanBall z (h / 16)) p f ≤ Cgrad *
            (eLpMeanNormOn (euclideanBall z (h / 8)) 2 g + eLpMeanNormOn (euclideanBall z (h / 8)) p H)) →
        eLpMeanNormOn (cube y (2 * h)) p f ≤ C * (Cgrad *
          (K * eLpMeanNormOn (cube y (3 * h)) 2 g + ENNReal.ofReal B)) := by
  obtain ⟨C, hC, hCover⟩ := exists_faceCover_norm_bound d p hp
  obtain ⟨k, hk, hkM⟩ := exists_doubleBall_normalizedVolume_le d
  let K := k ^ (1 / (2 : ℝ≥0∞)).toReal
  have hK : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hk
  refine ⟨C, K, hC, hK, ?_⟩
  intro y h hh f g H Cgrad B hB hf hfm hHm hHB hloc
  let Q2 := cube y (2 * h)
  let Q3 := cube y (3 * h)
  have hsub : Q2 ⊆ Q3 := by
    intro x hx j hj
    exact ⟨by linarith only [hh, (hx j hj).1], by linarith only [hh, (hx j hj).2]⟩
  have hm : AEStronglyMeasurable f (normalizedVolumeOn Q2) := by
    rw [normalizedVolumeOn]
    exact (hfm.mono_measure (Measure.restrict_mono_set volume hsub)).smul_measure
      (volume Q2)⁻¹
  apply hCover y h hh f _ hf hm
  intro z hz
  let O := euclideanBall z (h / 8)
  have hO : 0 < volume O := volume_euclideanBall_pos z (by positivity)
  have hOt : volume O < ∞ := (volume_euclideanBall_ne_top z (by positivity)).lt_top
  let : IsProbabilityMeasure (normalizedVolumeOn O) :=
    isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hO hOt
  have hhM := Measure.restrict_mono_set volume hz
  have hH : eLpMeanNormOn O p H ≤ ENNReal.ofReal B := by
    have hmH : AEStronglyMeasurable H (normalizedVolumeOn O) := (hHm.mono_measure hhM).smul_measure (volume O)⁻¹
    have hHB' : ∀ᵐ x ∂normalizedVolumeOn O, |H x| ≤ B := Measure.ae_smul_measure_le (volume O)⁻¹ (ae_mono hhM hHB)
    refine (eLpNorm_mono_ae_real (g := fun _ => B) hmH (hHB'.mono fun x hx => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]; exact hx
    · rw [eLpNorm_const B (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero _), measure_univ,
        ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_of_nonneg hB]
  have hE : eLpMeanNormOn O 2 g ≤ K * eLpMeanNormOn Q3 2 g :=
    eLpNorm_le_of_measure_le_smul (hkM y z h hh hz)
  exact (hloc z hz).trans (mul_le_mul_right (add_le_add hE hH) _)

end IsotropicDrift.Foundations.FacesCore
