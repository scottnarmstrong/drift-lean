/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dimensional thresholds for the exterior density estimate

The observation-scale parameters and the radius of the exterior pocket
are those of Section 8.
-/

public section

namespace IsotropicDrift.Construction

/-- Dimensional choices for the two-scale cut, the big-ball angles and
the volume budget of the tiny balls. -/
theorem exists_extension_density_constants {d : ℕ} (hd : 3 ≤ d) :
    ∃ (e H σ R G v : ℝ), 0 < e ∧ e ≤ 1 ∧ e ≤ H ∧ 4 ≤ H ∧
      0 < σ ∧ σ ≤ 1 ∧ H * σ < e ∧ 2 ≤ R ∧ 1 / e ≤ R ∧ 1 < (R - 1) * (e * σ) ∧
      0 < G ∧ G ≤ 1 ∧ G * H < e * σ ∧ 2 * G + 4 / H ≤ 1 / (10 * (d : ℝ)) ∧
      0 < v ∧ (3 * e) ^ d + v ≤ (1 / (8 * Real.sqrt (d : ℝ))) ^ d / 2 := by
  let D := (d : ℝ)
  let e := 1 / (1000 * (D + 1))
  let H := 10 ^ 5 * (D + 1) ^ 2
  let σ := e / (2 * H)
  let G := min ((e * σ) / (2 * H)) (1 / (100 * D))
  let δ := 1 / (8 * Real.sqrt D)
  let R := 3 + 1 / e + 2 / (e * σ)
  have hD₁ : 1 ≤ D := by
    dsimp only [D]
    exact_mod_cast (show 1 ≤ d by omega)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD₁
  have he : 0 < e := by dsimp [e]; positivity
  have he₁ : e ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hD₁])
  have hH₁ : 400 * D ≤ H := by
    change 400 * D ≤ 10 ^ 5 * (D + 1) ^ 2
    nlinarith only [hD₀, sq_nonneg D]
  have hH : 4 ≤ H := by linarith only [hH₁, hD₁]
  have hH₀ : 0 < H := (by norm_num : (0 : ℝ) < 4).trans_le hH
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ₁ : σ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [he₁, hH])
  have hσH : H * σ < e := by
    have hh : H * σ = e / 2 := by dsimp [σ]; field_simp [hH₀.ne']
    rw [hh]
    exact half_lt_self he
  have heσ : 0 < e * σ := mul_pos he hσ
  have hB : 0 < 1 / e := by positivity
  have hC : 0 < 2 / (e * σ) := by positivity
  have hR : 2 ≤ R := by dsimp [R]; linarith only [hB, hC]
  have hsep : 1 < (R - 1) * (e * σ) := by
    have h := mul_lt_mul_of_pos_right (show 2 / (e * σ) < R - 1 by
      dsimp [R]
      linarith only [hB]) heσ
    rw [div_mul_cancel₀ _ heσ.ne'] at h
    linarith only [h]
  have hG : 0 < G := lt_min (by positivity) (by positivity)
  have hG₁ : G ≤ 1 := (min_le_right _ _).trans ((div_le_one (by positivity)).mpr
    (by linarith only [hD₁]))
  have hGsmall : G * H < e * σ := by
    have h := mul_le_mul_of_nonneg_right (min_le_left ((e * σ) / (2 * H)) (1 / (100 * D))) hH₀.le
    have hh : (e * σ / (2 * H)) * H = e * σ / 2 := by field_simp [hH₀.ne']
    rw [hh] at h
    exact h.trans_lt (half_lt_self heσ)
  have hangle : 2 * G + 4 / H ≤ 1 / (10 * D) := by
    have hh : 4 / H ≤ 1 / (100 * D) := (div_le_div_iff₀ hH₀ (by positivity)).mpr
      (by linarith only [hH₁])
    have hG' : G ≤ 1 / (100 * D) := min_le_right _ _
    have hc : 0 ≤ 1 / (100 * D) := by positivity
    have heq : 1 / (10 * D) = 10 * (1 / (100 * D)) := by ring
    rw [heq]
    linarith only [hh, hG', hc]
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD₀
  have hsD : Real.sqrt D ≤ D + 1 := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by linarith only [hD₀])
    rw [Real.sq_sqrt hD₀.le]
    nlinarith only [hD₀, sq_nonneg D]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hTiny : 3 * e ≤ δ / 4 := by
    calc
      _ = 3 / (1000 * (D + 1)) := by dsimp [e]; ring
      _ ≤ 1 / (32 * Real.sqrt D) := (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by linarith only [hsD, hD₀])
      _ = _ := by dsimp [δ]; ring
  have hm : (3 * e) ^ d ≤ δ ^ d / 4 := by
    have hp : (1 / 4 : ℝ) ^ d ≤ (1 / 4 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_one] at hp
    calc
      _ ≤ (δ / 4) ^ d := pow_le_pow_left₀ (by positivity) hTiny d
      _ = δ ^ d * (1 / 4 : ℝ) ^ d := by rw [← mul_pow]; congr 1; ring
      _ ≤ δ ^ d * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hp (pow_nonneg hδ.le _)
      _ = δ ^ d / 4 := by ring
  refine ⟨e, H, σ, R, G, δ ^ d / 4, he, he₁, he₁.trans (by linarith only [hH]), hH,
    hσ, hσ₁, hσH, hR, ?_, hsep, hG, hG₁, hGsmall, hangle, by positivity, ?_⟩
  · dsimp [R]
    linarith only [hC]
  · linarith only [hm]

end IsotropicDrift.Construction

end
