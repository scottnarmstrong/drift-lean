/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GoodLambda.MaximalLevel
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Splitting and measuring local witnesses -/

public section

open PDE MeasureTheory Set
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda

variable {d : ℕ}

private theorem vecNormSq_zero : vecNormSq (0 : Vec d) = 0 := by
  simp [vecNormSq_eq_sum_sq]

private theorem energy_add_le_on_ball {f g h : Vec d → Vec d} {x : Vec d} {t : ℝ}
    (hf : AEMeasurable (fun y => vecNormSq (f y)) (volume.restrict (eBall x t)))
    (hg : AEMeasurable (fun y => vecNormSq (g y)) (volume.restrict (eBall x t)))
    (hh : ∀ y ∈ eBall x t, h y = f y + g y) :
    ballEnergy h x t ≤ 2 * (ballEnergy f x t + ballEnergy g x t) := by
  let U := eBall x t
  let F := fun y => ENNReal.ofReal (vecNormSq (f y))
  let G := fun y => ENNReal.ofReal (vecNormSq (g y))
  have hF : AEMeasurable F (volume.restrict U) := hf.ennreal_ofReal
  have hG : AEMeasurable G (volume.restrict U) := hg.ennreal_ofReal
  have hbound : ∀ᵐ y ∂volume.restrict U, ENNReal.ofReal (vecNormSq (h y)) ≤ 2 * (F y + G y) := by
    by_cases ht : 0 < t
    · filter_upwards [ae_restrict_mem (μ := volume) (isOpen_eBall x t).measurableSet] with y hy
      have hle := ENNReal.ofReal_le_ofReal (vecNormSq_add_le (f y) (g y))
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_add (vecNormSq_nonneg _) (vecNormSq_nonneg _), ENNReal.ofReal_ofNat] at hle
      simpa only [hh y hy, F, G] using hle
    · have hU : U = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
        ht ((vecEuclideanNorm_nonneg (y - x)).trans_lt hy)
      simp only [hU, Measure.restrict_empty, ae_zero, Filter.eventually_bot]
  have hi := lintegral_mono_ae hbound
  change (∫⁻ y in U, ENNReal.ofReal (vecNormSq (h y))) ≤
    ∫⁻ y in U, 2 * (F + G) y at hi
  rw [lintegral_const_mul'' _ (hF.add hG), Pi.add_def, lintegral_add_left' hF] at hi
  unfold ballEnergy
  calc
    _ ≤ (volume U)⁻¹ * (2 * ((∫⁻ y in U, F y) + ∫⁻ y in U, G y)) :=
      mul_le_mul_right hi _
    _ = _ := by
      rw [← mul_assoc, mul_comm (volume U)⁻¹ 2, mul_assoc, mul_add]

/-- Above the long-radius bound, every maximal witness lies at a radius
less than r and splits into a witness for one component at one quarter
of the threshold (Section 8). -/
theorem split_local_witness {u f g : Vec d → Vec d} {l : Vec d → ℝ≥0}
    {x : Vec d} {r : ℝ} {Λ : ℝ≥0∞}
    (hu : Λ < truncatedBallMaximal u l x)
    (hlong : ∀ t : ℝ, (l x : ℝ) < t → r ≤ t → ballEnergy u x t ≤ Λ)
    (hf : ∀ t < r, AEMeasurable (fun y => vecNormSq (f y)) (volume.restrict (eBall x t)))
    (hg : ∀ t < r, AEMeasurable (fun y => vecNormSq (g y)) (volume.restrict (eBall x t)))
    (hsplit : ∀ t < r, ∀ y ∈ eBall x t, u y = f y + g y) :
    ∃ t : ℝ, (l x : ℝ) < t ∧ t < r ∧
      (Λ / 4 < ballEnergy f x t ∨ Λ / 4 < ballEnergy g x t) := by
  obtain ⟨t, ht⟩ := lt_iSup_iff.mp hu
  obtain ⟨hlt, hb⟩ := lt_iSup_iff.mp ht
  have htr : t < r := lt_of_not_ge fun h => hb.not_ge (hlong t hlt h)
  refine ⟨t, hlt, htr, ?_⟩
  by_contra! hn
  have hquarter : ((2 : ℝ≥0∞) * ((Λ / 4) + Λ / 4)) = Λ := by
    rw [div_eq_mul_inv, ← add_mul, ← two_mul, ← mul_assoc, ← mul_assoc,
      show (2 : ℝ≥0∞) * 2 = 4 by norm_num, mul_comm (4 : ℝ≥0∞) Λ, mul_assoc]
    rw [ENNReal.mul_inv_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num), mul_one]
  apply hb.not_ge
  exact (energy_add_le_on_ball (hf t htr) (hg t htr) (hsplit t htr)).trans
    ((mul_le_mul_right (add_le_add hn.1 hn.2) 2).trans_eq hquarter)

/-- Weak (1,1) for witnesses contained in a specified ball, used at
Section 8. The squared field is extended by
zero outside that ball. -/
theorem volume_local_witness_le {f : Vec d → Vec d} {z : Vec d} {s T : ℝ}
    (hs : 0 < s) (hT : 0 < T) (hf : IntegrableOn (fun y => vecNormSq (f y)) (eBall z s)) :
    volume {x | ∃ t : ℝ, 0 < t ∧ eBall x t ⊆ eBall z s ∧ ENNReal.ofReal T < ballEnergy f x t} ≤
      ENNReal.ofReal ((3 : ℝ) ^ d / T) *
        (volume (eBall z s) * ballEnergy f z s) := by
  let U := eBall z s
  let F := U.indicator f
  have hm := (isOpen_eBall z s).measurableSet
  have hpoint (y : Vec d) : vecNormSq (F y) = U.indicator (fun y => vecNormSq (f y)) y := by
    by_cases hy : y ∈ U
    · dsimp only [F]
      rw [indicator_of_mem hy, indicator_of_mem hy]
    · dsimp only [F]
      rw [indicator_of_notMem hy, indicator_of_notMem hy, vecNormSq_zero]
  have hF : Integrable (fun y => vecNormSq (F y)) volume := by
    simp_rw [hpoint]
    exact hf.integrable_indicator hm
  have hEq : (∫⁻ y, ENNReal.ofReal (vecNormSq (F y))) =
      volume U * ballEnergy f z s := by
    have he (y : Vec d) : ENNReal.ofReal (vecNormSq (F y)) =
        U.indicator (fun w => ENNReal.ofReal (vecNormSq (f w))) y := by
      rw [hpoint]
      by_cases hy : y ∈ U
      · rw [indicator_of_mem hy, indicator_of_mem hy]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, ENNReal.ofReal_zero]
    simp_rw [he]
    rw [lintegral_indicator hm, ballEnergy, ← mul_assoc, ENNReal.mul_inv_cancel
      (volume_eBall_pos z hs).ne' (volume_eBall_ne_top z hs), one_mul]
  calc
    _ ≤ volume {x | ENNReal.ofReal T < truncatedBallMaximal F (fun _ => 0) x} := by
      apply measure_mono
      rintro x ⟨t, ht, hsub, hlarge⟩
      have henergy : ballEnergy f x t = ballEnergy F x t := by
        unfold ballEnergy
        congr 1
        apply setLIntegral_congr_fun (isOpen_eBall x t).measurableSet
        intro y hy
        dsimp only [F]
        rw [indicator_of_mem (hsub hy)]
      exact (hlarge.trans_eq henergy).trans_le
        (ballEnergy_le_truncatedBallMaximal F (fun _ => 0)
          (show ((0 : ℝ≥0) : ℝ) < t from ht))
    _ ≤ _ := by rw [← hEq]; exact volume_truncatedBallMaximal_gt_le _ _ hF hT

end IsotropicDrift.Foundations.GradientCore

end
