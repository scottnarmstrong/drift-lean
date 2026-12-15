/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.ScalarFlux
public import IsotropicDrift.Foundations.Poincare.SegmentRiesz

/-!
# Initial current from the protected segment geometry

The support geometry in Section 4 of an earlier version (E.2) places the observation-to-anchor
segments in the older exterior. Using the same segment bound in a dual
pairing gives a zero-normal current whose entire gradient domain can be
chosen inside that older exterior.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

/-- The segment reachability estimate gives an initial zero-normal flux
on the protected domain for data supported on the observation patch.
The bound records the segment length, the reference volume, and the
ordinary Sobolev exponent loss of the observation patch. -/
theorem exists_flux_on_protected_segments (hd : 2 ≤ d)
    {p h a : ℝ} (hp : 1 < p) (hpd : Real.conjExponent p < d)
    (hha : h.HolderConjugate a) (ha : a ≤ sobolevConjugate d (Real.conjExponent p)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {W A B : Set (Vec d)}, IsOpen W →
      MeasurableSet A → MeasurableSet B → A ⊆ W → B ⊆ W → volume W < ∞ → 0 < volume B →
      (∀ x ∈ A, ∀ b ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • b ∈ W) →
      ∀ {D : ℝ}, 0 < D → (∀ x ∈ A, ∀ b ∈ B, vecEuclideanNorm (x - b) ≤ D) →
      ∀ {g : Vec d → ℝ}, MemLpOn A (ENNReal.ofReal h) g → MeanZeroOn A g →
        ∃ w : Vec d → Vec d, GradMemLpOn W (ENNReal.ofReal p) w ∧
          euclideanFieldELpNormOn W (ENNReal.ofReal p) w ≤
            C * ENNReal.ofReal (D ^ d / (volume B).toReal) *
              volume A ^ (1 / a - 1 / sobolevConjugate d (Real.conjExponent p)) *
                eLpNormOn A (ENNReal.ofReal h) g ∧
          ∀ u : W1pFunction W (ENNReal.ofReal (Real.conjExponent p)),
            (∫ x in W, vecDot (w x) (u.grad x)) = ∫ x in A, g x * u x := by
  let s := Real.conjExponent p
  let S := sobolevConjugate d s
  let δ := 1 / a - 1 / S
  have hs : 1 < s := (Real.HolderConjugate.conjExponent hp).symm.lt
  have ha₀ : 0 < a := hha.symm.pos
  have hS₀ : 0 < S := sobolevConjugate_pos (zero_lt_one.trans hs) hpd
  have hδ : 0 ≤ δ := sub_nonneg.mpr (one_div_le_one_div_of_le ha₀ ha)
  obtain ⟨C, hC, hP⟩ := exists_eLpNorm_sub_average_le_of_segments_w1p hd hs hpd
  refine ⟨C * ENNReal.ofReal ((d : ℝ)⁻¹), ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,
    fun {W A B} hW hA hB hAW hBW hWfin hBpos hseg {D} hD hdiam {g} hg hg₀ => ?_⟩
  let L := C * ENNReal.ofReal ((d : ℝ)⁻¹) * ENNReal.ofReal (D ^ d / (volume B).toReal)
  have hLfin : L ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top
  have hAfin : volume A < ∞ := (measure_mono hAW).trans_lt hWfin
  have heq : ENNReal.ofReal (volume B).toReal⁻¹ * ENNReal.ofReal (D ^ d / (d : ℝ)) * C = L := by
    dsimp only [L]
    simp only [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg hD.le _)]
    ring
  have hLocal (u : W1pFunction W (ENNReal.ofReal s)) :
      ∃ c : ℝ, eLpNormOn A (ENNReal.ofReal a) (fun x => u x - c) ≤
        (L * volume A ^ δ) * euclideanFieldELpNormOn W (ENNReal.ofReal s) u.grad := by
    let c := integralAverage B u
    refine ⟨c, ?_⟩
    have h := hP hW hA hB hAW hBW hWfin hBpos hseg hD hdiam u
    rw [heq] at h
    have hn := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal ha)
      ((memLpOn_mono hAW u.memLp).aestronglyMeasurable.sub (aestronglyMeasurable_const (b := c)))
    rw [ENNReal.toReal_ofReal ha₀.le, ENNReal.toReal_ofReal hS₀.le, Measure.restrict_apply_univ] at hn
    exact hn.trans ((mul_le_mul_left h (volume A ^ δ)).trans_eq (by ac_rfl))
  exact exists_flux_of_centered_sobolevOn hWfin hAW hp hha
    (ENNReal.mul_ne_top hLfin (ENNReal.rpow_ne_top_of_nonneg hδ hAfin.ne)) hLocal hg hg₀

end IsotropicDrift.Foundations.Poincare
