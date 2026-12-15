/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GoodLambda.MaximalLevel
public import IsotropicDrift.Foundations.GradientCore.LocalWitness
import IsotropicDrift.Foundations.GradientCore.BallCover

/-! # Measuring witnesses at radii below the sampling scale -/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda

variable {d : ℕ}

private theorem energy_le_of_field_bound {f L : Vec d → Vec d} {x : Vec d} {t T : ℝ}
    (ht : 0 < t) (hT : 0 ≤ T)
    (hL : ∀ y ∈ eBall x t, vecNormSq (L y) ≤ T)
    (hE : IntegrableOn (fun y => vecNormSq (f y - L y)) (eBall x t)) :
    ballEnergy f x t ≤ 2 * (ENNReal.ofReal T + ballEnergy (fun y => f y - L y) x t) := by
  let U := eBall x t
  let E := fun y => ENNReal.ofReal (vecNormSq (f y - L y))
  have hμ : AEMeasurable E (volume.restrict U) := hE.aemeasurable.ennreal_ofReal
  have hi : (∫⁻ y in U, ENNReal.ofReal (vecNormSq (f y))) ≤
      ∫⁻ y in U, 2 * (ENNReal.ofReal T + E y) := by
    apply setLIntegral_mono' (isOpen_eBall x t).measurableSet
    intro y hy
    have hh := vecNormSq_add_le (L y) (f y - L y)
    rw [show L y + (f y - L y) = f y by abel] at hh
    have hle := hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (hL y hy) _) (by norm_num))
    apply ENNReal.ofReal_le_ofReal at hle
    rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add hT (vecNormSq_nonneg _)] at hle
  change (∫⁻ y in U, ENNReal.ofReal (vecNormSq (f y))) ≤
    ∫⁻ y in U, 2 * ((fun _ : Vec d => ENNReal.ofReal T) + E) y at hi
  rw [lintegral_const_mul'' _ (aemeasurable_const.add hμ), Pi.add_def,
    lintegral_add_left' aemeasurable_const, setLIntegral_const] at hi
  have hV₀ := (volume_eBall_pos x ht).ne'
  have hVt := volume_eBall_ne_top x ht
  unfold ballEnergy
  calc
    _ ≤ (volume U)⁻¹ * (2 * (ENNReal.ofReal T * volume U + ∫⁻ y in U, E y)) :=
      mul_le_mul_right hi _
    _ = _ := by
      rw [← mul_assoc, mul_comm (volume U)⁻¹ 2, mul_assoc, mul_add,
        mul_comm (ENNReal.ofReal T) (volume U), ← mul_assoc,
        ENNReal.inv_mul_cancel hV₀ hVt, one_mul]

/-- The covering and weak-type estimate for the short witnesses at
Section 8. Here T = A₀ λ/16, and δ bounds the mean squared
error on each enlarged covering ball. -/
theorem volume_small_witness_le (f : Vec d → Vec d) {X : Set (Vec d)}
    {z : Vec d} {r s T : ℝ} (hX : X ⊆ eBall z r) (hs : 0 < s) (hsr : s ≤ r)
    (hT : 0 < T) (δ : ℝ≥0∞)
    (hL : ∀ x ∈ X, ∃ L : Vec d → Vec d,
      (∀ y ∈ eBall x (6 * s / 5), vecNormSq (L y) ≤ T) ∧
      IntegrableOn (fun y => vecNormSq (f y - L y)) (eBall x (6 * s / 5)) ∧
      ballEnergy (fun y => f y - L y) x (6 * s / 5) ≤ δ) :
    volume {x ∈ X | ∃ t : ℝ, 0 < t ∧ t ≤ s / 5 ∧
      4 * ENNReal.ofReal T < ballEnergy f x t} ≤
        ENNReal.ofReal ((3 : ℝ) ^ d / T) * ENNReal.ofReal ((6 / 5 : ℝ) ^ d) *
          δ * ENNReal.ofReal ((6 : ℝ) ^ d) * volume (eBall z r) := by
  classical
  obtain ⟨J, hJX, hJcount, hcover, hvol⟩ := exists_eBall_cover_with_volume hX hs hsr
  have : Countable J := hJcount.to_subtype
  have he (j : J) := hL (j : Vec d) (hJX j.property)
  choose L hsup hi hδ using he
  let W := fun j : J => {x : Vec d | ∃ t : ℝ, 0 < t ∧
    eBall x t ⊆ eBall (j : Vec d) (6 * s / 5) ∧
    ENNReal.ofReal T < ballEnergy (fun y => f y - L j y) x t}
  have hsub : {x ∈ X | ∃ t : ℝ, 0 < t ∧ t ≤ s / 5 ∧
      4 * ENNReal.ofReal T < ballEnergy f x t} ⊆ ⋃ j, W j := by
    rintro x ⟨hx, t, ht, hts, hbig⟩
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcover hx)
    have hmem : eBall x t ⊆ eBall (j : Vec d) (6 * s / 5) := by
      have hdist : vecEuclideanNorm (x - (j : Vec d)) < s := hxj
      exact eBall_subset_of_norm_add_le (by linarith only [hdist, hts])
    refine mem_iUnion.mpr ⟨j, t, ht, hmem, ?_⟩
    apply lt_of_not_ge
    intro hle
    have he := energy_le_of_field_bound ht hT.le (fun y hy => hsup j y (hmem hy))
      ((hi j).mono_set hmem)
    apply hbig.not_ge
    exact he.trans ((mul_le_mul_right (add_le_add le_rfl hle) 2).trans_eq (by ring))
  have hw (j : J) : volume (W j) ≤
      ENNReal.ofReal ((3 : ℝ) ^ d / T) * ENNReal.ofReal ((6 / 5 : ℝ) ^ d) *
        δ * volume (eBall (j : Vec d) s) := by
    calc
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ d / T) *
          (volume (eBall (j : Vec d) (6 * s / 5)) * ballEnergy (fun y => f y - L j y)
            (j : Vec d) (6 * s / 5)) := volume_local_witness_le (by positivity) hT (hi j)
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ d / T) *
          (volume (eBall (j : Vec d) (6 * s / 5)) * δ) :=
        mul_le_mul_right (mul_le_mul_right (hδ j) _) _
      _ = _ := by
        rw [show 6 * s / 5 = (6 / 5 : ℝ) * s by ring,
          volume_eBall_dilate (j : Vec d) (j : Vec d) hs (by norm_num)]
        ac_rfl
  calc
    _ ≤ volume (⋃ j, W j) := measure_mono hsub
    _ ≤ ∑' j, volume (W j) := measure_iUnion_le _
    _ ≤ ∑' j : J, ENNReal.ofReal ((3 : ℝ) ^ d / T) *
        ENNReal.ofReal ((6 / 5 : ℝ) ^ d) * δ * volume (eBall (j : Vec d) s) :=
      ENNReal.tsum_le_tsum hw
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact (mul_le_mul_right hvol _).trans_eq (by ac_rfl)

end IsotropicDrift.Foundations.GradientCore

end
