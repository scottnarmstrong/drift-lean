/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Plain and volume-normalized `L^{2d}` norms on a cube

On the cube `Q_s(y)` one has `|Q_s|^{1/(2d)} = s^{1/2}`, so a plain norm bound
`‖F‖_{L^{2d}(Q_s)} ≤ c s^{1/2}` is the normalized bound `s ‖F‖_{L̲^{2d}(Q_s)} ≤ s c`, and a
supremum bound `|F| ≤ G` gives the plain bound `G s^{1/2}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- A plain bound by `c s^{1/2}` is a normalized bound by `c`. -/
theorem newres_cube_avg_of_plain (hd : 0 < d) (y : Vec d) {s : ℝ} (hs : 0 < s) {c : ℝ}
    (F : Vec d → Vec d)
    (h : vecLpNorm (2 * d : ℕ) (cube y s) F ≤ ENNReal.ofReal (c * s ^ (1 / 2 : ℝ))) :
    vecAvgLpNorm (2 * d : ℕ) (cube y s) F ≤ ENNReal.ofReal c := by
  have hvol := Foundations.PoincareForms.volume_cube y hs
  have hlt := Foundations.PoincareForms.volume_cube_lt_top y hs
  have hne : volume (cube y s) ≠ ⊤ := hlt.ne
  unfold vecAvgLpNorm
  rw [Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hne]
  have hx : (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal = (2 * (d : ℝ))⁻¹ := by
    rw [one_div, ENNReal.toReal_inv, DriftLimit.exponent_toReal]
  rw [hx, ENNReal.inv_rpow, DriftLimit.volume_cube_rpow hd y hs]
  have h' : eLpNorm (fun x => vecEuclideanNorm (F x)) (2 * d : ℕ) (volume.restrict (cube y s)) ≤
      ENNReal.ofReal (c * s ^ (1 / 2 : ℝ)) := h
  have hsq : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs _
  calc (ENNReal.ofReal (s ^ (1 / 2 : ℝ)))⁻¹ * eLpNorm (fun x => vecEuclideanNorm (F x))
        (2 * d : ℕ) (volume.restrict (cube y s))
      ≤ (ENNReal.ofReal (s ^ (1 / 2 : ℝ)))⁻¹ * ENNReal.ofReal (c * s ^ (1 / 2 : ℝ)) :=
        mul_le_mul' le_rfl h'
    _ ≤ ENNReal.ofReal c := by
        rcases le_or_gt c 0 with hc | hc
        · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc hsq.le)]
          simp
        · rw [ENNReal.ofReal_mul hc.le, ← mul_assoc, mul_comm _ (ENNReal.ofReal c), mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hsq).ne' ENNReal.ofReal_ne_top,
            mul_one]

/-- A supremum bound gives a plain bound. -/
theorem newres_cube_plain_of_sup (hd : 0 < d) (y : Vec d) {s : ℝ} (hs : 0 < s) {G : ℝ} (hG : 0 ≤ G)
    (F : Vec d → Vec d)
    (hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (F x)) (volume.restrict (cube y s)))
    (hF : ∀ᵐ x ∂volume.restrict (cube y s), vecEuclideanNorm (F x) ≤ G) :
    vecLpNorm (2 * d : ℕ) (cube y s) F ≤ ENNReal.ofReal (G * s ^ (1 / 2 : ℝ)) := by
  have hae : ∀ᵐ x ∂volume.restrict (cube y s), ‖vecEuclideanNorm (F x)‖ ≤ G :=
    hF.mono fun x hx => by rwa [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
  have h1 := eLpNorm_le_of_ae_bound (p := ((2 * d : ℕ) : ℝ≥0∞)) hm hae
  have hx : (((2 * d : ℕ) : ℝ≥0∞)).toReal⁻¹ = (2 * (d : ℝ))⁻¹ := by
    rw [DriftLimit.exponent_toReal]
  rw [hx, Measure.restrict_apply_univ, DriftLimit.volume_cube_rpow hd y hs] at h1
  have hsq : 0 ≤ s ^ (1 / 2 : ℝ) := Real.rpow_nonneg hs.le _
  calc vecLpNorm (2 * d : ℕ) (cube y s) F ≤ _ := h1
    _ = ENNReal.ofReal (G * s ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_mul hG, mul_comm]

/-- `Q_s(y) ⊆ Q_R(c)` forces `|y_i - c_i| + s/2 ≤ R/2`. -/
theorem newres_cube_center_le {y c : Vec d} {s R : ℝ} (hs : 0 < s) (h : cube y s ⊆ cube c R)
    (i : Fin d) : |y i - c i| + s / 2 ≤ R / 2 := by
  classical
  have hy : y ∈ cube y s := fun j _ => by
    simp only [Set.mem_Ioo]; constructor <;> linarith only [hs]
  have hyc := h hy i (Set.mem_univ i)
  simp only [Set.mem_Ioo] at hyc
  have hya : |y i - c i| < R / 2 := abs_lt.mpr ⟨by linarith only [hyc.1], by linarith only [hyc.2]⟩
  by_contra hlt
  push Not at hlt
  set a := y i - c i with ha
  set t : ℝ := (s / 2 + (R / 2 - |a|)) / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith only [hs, hya]
  have hts : t < s / 2 := by rw [ht]; linarith only [hlt]
  have htR : R / 2 - |a| < t := by rw [ht]; linarith only [hlt]
  set w : Vec d := Function.update y i (y i + (if 0 ≤ a then t else -t)) with hw
  have hwQ : w ∈ cube y s := by
    intro j _
    simp only [Set.mem_Ioo]
    by_cases hj : j = i
    · subst hj
      rw [hw, Function.update_self]
      by_cases ha0 : 0 ≤ a
      · simp only [ha0, ite_true]; constructor <;> linarith only [hts, ht0]
      · simp only [ha0, ite_false]; constructor <;> linarith only [hts, ht0]
    · rw [hw, Function.update_of_ne hj]
      constructor <;> linarith only [hs]
  have hwc := h hwQ i (Set.mem_univ i)
  simp only [Set.mem_Ioo, hw, Function.update_self] at hwc
  by_cases ha0 : 0 ≤ a
  · simp only [ha0, ite_true] at hwc
    rw [abs_of_nonneg ha0] at htR
    linarith only [hwc.2, htR, ha]
  · simp only [ha0, ite_false] at hwc
    push Not at ha0
    rw [abs_of_neg ha0] at htR
    linarith only [hwc.1, htR, ha]

/-- Cubes with a common centre are monotone in the side. -/
theorem newres_cube_mono (y : Vec d) {s t : ℝ} (h : s ≤ t) : cube y s ⊆ cube y t := by
  intro x hx i hi
  have := hx i hi
  simp only [Set.mem_Ioo] at this ⊢
  constructor <;> linarith only [this.1, this.2, h]

end IsotropicDrift.Construction

end
